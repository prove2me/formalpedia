-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaProd.exists_equiv_prodIrr_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:29.780481+00:00
-- url     : https://prove2.me/submissions/d0cb7e53-e51e-4ce8-98d8-034914013106

import Mathlib
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseInvolutionApply
import Definitions.hex_aa.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanContragredient
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaProd
variable {A : Type} [CommRing A]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ThetaProd
theorem _root_.solution {h N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {R : Representation ℂ (GL (Fin N) k) V} {y z : Fin h → IrrGL k} (hyz : y = z) (hy : ∑ a, (y a).1 = N)
    (H : Nonempty (R.Equiv (prodIrr y hy))) : ∃ hz : ∑ a, (z a).1 = N, Nonempty (R.Equiv (prodIrr z hz)) := by
  subst hyz
  exact ⟨hy, H⟩
end GlobalTheory.CompanionTheory.ThetaProd
