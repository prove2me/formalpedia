-- Prove2me | solution 1 for GlobalTheory.Ker.SignVac.one_smul_hatA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:02:38.91521+00:00
-- url     : https://prove2.me/submissions/8587cf41-fae2-4bea-b874-da2c5125a4b5

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwoStatement
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Theorems.hex_f6.hex_9e.Thm_GlobalTheory_Ker_SignVac_hatA_induction
import Theorems.hex_7a.hex_7d.Thm_GlobalTheory_LatVac_tmul_smul_finTens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.SignVac
open GlobalTheory.LatVac GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D}
variable {A : AddSubgroup (Matrix (Fin S.rank) (Fin T.rank) D.host.E)}
namespace GlobalTheory.Ker.SignVac
theorem _root_.solution {u : WO S T} (hu : u ∈ hatA S T A) :
    (pairA D.host.F 0 1 ⊗ₜ[D.host.F] (1 : D.host.E) : Formalism.L2.Theta.AE D) • u = u := by
  refine hatA_induction (p := fun u => (pairA D.host.F 0 1 ⊗ₜ[D.host.F] (1 : D.host.E) : Formalism.L2.Theta.AE D) • u = u)
    ?_ ?_ ?_ ?_ hu
  · intro α _ y _
    rw [tmul_smul_finTens, one_mul, one_smul]
  · rw [smul_zero]
  · intro x y hx hy; rw [smul_add, hx, hy]
  · intro x hx; rw [smul_neg, hx]
end GlobalTheory.Ker.SignVac
