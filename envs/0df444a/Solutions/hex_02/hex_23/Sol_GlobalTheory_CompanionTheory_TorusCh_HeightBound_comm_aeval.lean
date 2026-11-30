-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.HeightBound.comm_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:01:28.092067+00:00
-- url     : https://prove2.me/submissions/d66c45c1-a161-48d0-af02-b6fbdcdc4c78

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.HeightBound
variable {K : Type} [Field K] {n r : ℕ}
variable {R : Type*} [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
namespace GlobalTheory.CompanionTheory.TorusCh.HeightBound
theorem _root_.solution (γ : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin n) R)
    (hX : X * γ.map (algebraMap K R) = γ.map (algebraMap K R) * X) (h : K[X]) :
    X * (aeval γ h).map (algebraMap K R) = (aeval γ h).map (algebraMap K R) * X := by
  have e1 : (aeval γ h).map (algebraMap K R) =
      aeval (γ.map (algebraMap K R)) h := by
    have := Polynomial.aeval_algHom_apply ((Algebra.ofId K R).mapMatrix (m := Fin n)) γ h
    exact this.symm
  rw [e1]
  have h1 : Algebra.adjoin K {γ.map (algebraMap K R)} ≤ Subalgebra.centralizer K {X} := by
    refine Algebra.adjoin_le ?_
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact hX
  have h2 := h1 (Polynomial.aeval_mem_adjoin_singleton K (γ.map (algebraMap K R)) (p := h))
  rw [Subalgebra.mem_centralizer_iff] at h2
  exact h2 X rfl
end GlobalTheory.CompanionTheory.TorusCh.HeightBound
