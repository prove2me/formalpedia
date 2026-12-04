-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.approx_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:33.060705+00:00
-- url     : https://prove2.me/submissions/9758d48b-ae57-4b1c-b47e-b44bb4d842bd

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBall
import Definitions.hex_d2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepComplete
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_d6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedComplete
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosure
import Definitions.hex_74.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWach
import Theorems.hex_87.hex_04.Thm_GlobalTheory_HWL_Rational_near_of_mul
import Theorems.hex_d6.hex_2f.Thm_GlobalTheory_HWL_Rational_crd_fixed
import Theorems.hex_b8.hex_cd.Thm_GlobalTheory_HWL_Rational_sum_mem_subring
import Theorems.hex_1c.hex_14.Thm_GlobalTheory_HWL_Rational_near_of_crd
import Theorems.hex_7e.hex_3f.Thm_GlobalTheory_FlatInvariants_flat_invariant_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.Cyc
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ}
  {LL : FinExt l}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (hG : Good K s LL) (T : Subring (RW LL))
    (hO : ∀ o : ↥(OL LL), o ⊗ₜ[ℤ_[l]] (1 : WCb l) ∈ T) (t : RW LL) (ht : t ∈ T) (hπ : piR AI LL s * t = 1)
    (hgen : ∀ x ∈ (Set.range AI.εroot ∪
      {xb | ∃ c : Om l, c ∈ K0 K ∧ ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ c ^ m = 1 ∧ IsTiltOf c m xb}),
      fW LL (WittVector.teichmuller l x) ∈ T) (y : RW LL) (hy : FixH AI K y) (m : ℕ) :
    ∃ y0 ∈ T, NearPi AI LL s m (y - y0) := by
  have hle : Subring.closure (Set.range AI.εroot ∪
      {xb | ∃ c : Om l, c ∈ K0 K ∧ ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ c ^ m = 1 ∧ IsTiltOf c m xb}) ≤
      (T.comap (fW LL)).map (WittVector.constantCoeff : Loc.Ainf l →+* OCb l) :=
    Subring.closure_le.2 fun x hx =>
      ⟨WittVector.teichmuller l x, hgen x hx, WittVector.teichmuller_coeff_zero l x⟩
  choose N₀ hN using fun i =>
    GlobalTheory.FlatInvariants.flat_invariant_approx l P AI K s _ (crd_fixed hG y hy i) m
  choose u hu v huv using fun i => hN i (Finset.univ.sup N₀) (Finset.le_sup (Finset.mem_univ i))
  choose w hw hwu using fun i => hle (hu i)
  refine ⟨_, mul_mem (pow_mem ht (Finset.univ.sup N₀)) (sum_mem_subring T hO w hw),
    near_of_mul hπ (near_of_crd y _ m w v fun i => ?_)⟩
  have h5 : (w i).coeff 0 = u i := hwu i
  rw [h5]
  exact huv i
end GlobalTheory.HWL.Rational
