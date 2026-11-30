-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices.xId_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:51.131897+00:00
-- url     : https://prove2.me/submissions/604ff0de-6ebc-4cbe-8512-cc56ac9fc1c9

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_ca.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembership
import Definitions.hex_47.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemOfTestIdeal
import Definitions.hex_df.hex_48.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowSpanLocFreeBaseChange
import Definitions.hex_3f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChange
import Definitions.hex_df.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelGraphBaseChangeHolds
import Definitions.hex_a4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodness
import Definitions.hex_4b.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHolds
import Definitions.hex_5e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeDivisorIdealLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HaSteps GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
  {D : LieLatticeData Ω F n Sg r s} {R : Subalgebra o Ω} {p : ℕ} {w : Ω} {χ : Sg → F → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
theorem _root_.solution (hc : CharData R p w χ) (hb : D.Base R p w) (τ : Sg) (i : Fin n) :
    ∀ c ∈ D.xId (χ τ) i, c ∈ R := by
  intro c hc'
  have h : (c • fun x : Fin n → F => χ τ (x i)) ∈
    D.M ⊔ (vanSub Ω F n ((i : ℕ) + 1)).toAddSubgroup := hc'
  obtain ⟨g, hg, v, hv, e⟩ := AddSubgroup.mem_sup.1 h
  have hx : (Pi.single i (1 : F) : Fin n → F) ∈
      {x : Fin n → F | ∀ j : Fin n, (i : ℕ) + 1 ≤ (j : ℕ) → x j = 0} := by
    intro j hj
    have : j ≠ i := by
      rintro rfl
      omega
    exact Pi.single_eq_of_ne this _
  have hv0 : v (Pi.single i 1) = 0 := hv _ hx
  have hgR : g (Pi.single i 1) ∈ R := hb.M_le hg _ (Set.mem_univ _)
  have e1 := congrFun e (Pi.single i 1)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hv0, add_zero, smul_eq_mul,
    (hc.2.2.2.2 τ).2.1, mul_one] at e1
  rwa [← e1]
end GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
