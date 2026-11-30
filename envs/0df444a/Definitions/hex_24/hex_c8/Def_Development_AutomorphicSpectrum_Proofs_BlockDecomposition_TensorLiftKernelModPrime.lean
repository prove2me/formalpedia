-- Prove2me | Definitions.hex_24.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrime
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:16.901062+00:00
-- url     : https://prove2.me/theorems/24c880ec-aade-5bd6-ba7e-418add945e99
-- title:
--   Tensor Lift Kernel Mod Prime
-- statement:
--   Definitions and structural lemmas for Tensor Lift Kernel Mod Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorLiftKernelModPrime.lean

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_9e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingComparisonOfBaseStatement
import Definitions.hex_5f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingAdicCompletePrimeRegular
import Definitions.hex_48.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionSurjectiveAdditiveLinearStatement
import Definitions.hex_9c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionEqZeroIffCoeffsMemStatement
import Theorems.hex_2c.hex_74.Thm_GlobalTheory_CompanionTheory_TiltCompl_complete_tf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
noncomputable section
namespace GlobalTheory.CompanionTheory.TensOne
open TensorProduct
section Generic
variable {R S W C : Type} [CommRing R] [CommRing S] [CommRing W] [CommRing C]
  [Algebra R S] [Algebra R W] [Algebra R C]
def gsum (d : ℕ → S) (w : ℕ →₀ W) : S ⊗[R] W := w.sum fun k x => d k ⊗ₜ[R] x
end Generic
section Specific
variable {l : ℕ} [Fact l.Prime]
def base : PAlg l where
  A := Ob l
  s := RingHom.id _
  perf := inferInstance
  compl := GlobalTheory.CompanionTheory.TiltCompl.complete_tf.1
  tf := GlobalTheory.CompanionTheory.TiltCompl.complete_tf.2
def d (k : ℕ) : Acris l := AdicCompletion.of _ _ (ACris.dpowZero (xi0_mem (l := l)) k)
def r0 : Ainf l := WittVector.teichmuller l (pFlat l ^ l)
end Specific
end GlobalTheory.CompanionTheory.TensOne


