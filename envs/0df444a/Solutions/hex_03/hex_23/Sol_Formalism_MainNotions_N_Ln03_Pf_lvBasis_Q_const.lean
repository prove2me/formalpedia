-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvBasis_Q_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:39.217127+00:00
-- url     : https://prove2.me/submissions/f4379b1f-5861-4749-9962-8db3555397a7

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Theorems.hex_15.hex_18.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis_q__const_77cb9249986f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (j : ZMod n) : PowerSeries.constantCoeff (W.Q j) = (PD.p : O) := by
  have hφ : ∀ (a : LetA O n) (j : ZMod n),
      PowerSeries.constantCoeff (W.φA a j) = PowerSeries.constantCoeff (a (j - 1)) := by
    intro a j
    have e : W.φA a j = W.φ₀ (a (j - 1)) := rfl
    rw [e, constCoeff_algHom W.φ₀ (by rw [W.φ₀_X, map_mul, PowerSeries.constantCoeff_X, zero_mul])]
  have key : ∀ (k : ℕ) (j : ZMod n), PowerSeries.constantCoeff (((W.φA ^ k) W.q) j) = (PD.p : O) := by
    intro k
    induction k with
    | zero => intro j; exact lvBasis_q₀_const
    | succ k ih => intro j; rw [pow_succ', AlgHom.mul_apply, hφ, ih]
  exact key _ j
end Formalism.MainNotions.N.Ln03.Pf
