-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CoefDecay.Rw_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:17:12.14431+00:00
-- url     : https://prove2.me/submissions/5db3d1b1-e993-4525-a0dd-b2fa498c0c0a

import Definitions.hex_2c.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecayA
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Theorems.hex_c7.hex_0e.Thm_Formalism_L2_SG_Pf_CoefDecay_hasDeriv_R
import Theorems.hex_30.hex_b7.Thm_PI_ComplexConjugateDerivative_D_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CoefDecay
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
variable {σ : B.Mat k r → (H →L[ℂ] H)}
namespace Formalism.L2.SG.Pf.CoefDecay
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (B.GV k r) σ) {v' : H}
    (hv' : Formalism.MainNotions.S.IsSmoothVec (k := k) (r := r) σ v') (a : H) (T : Wq →L[ℂ] Wp) :
    ∀ w : List (B.Mat k r), (∀ X ∈ w, Formalism.MainNotions.S.InLieHpk k r X) → ∀ g ∈ B.GV k r,
      B.Rw w (cf σ a v' T) g = cf σ a (Formalism.MainNotions.S.dsigW σ w v') T g
  | [], _, _, _ => rfl
  | Y :: w, hw, g, hg => by
    have hw' : ∀ X ∈ w, Formalism.MainNotions.S.InLieHpk k r X := fun X hX => hw X (List.mem_cons_of_mem _ hX)
    have hY : Formalism.MainNotions.S.InLieHpk k r Y := hw Y List.mem_cons_self
    have hc := PI.ComplexConjugateDerivative.D_congr (E := Wq →L[ℂ] Wp) (b := false) (X := Y)
      (fun y hy => solution hσ hv' a T w hw' y hy) hg hY
    refine (hc : Formalism.REAL.RdV Y (B.Rw w (cf σ a v' T)) g = Formalism.REAL.RdV Y (cf σ a (Formalism.MainNotions.S.dsigW σ w v') T) g).trans ?_
    have hd := hasDeriv_R hσ hv' w hw' hY a hg
    show deriv (fun t : ℝ => ⟪a, σ (g * NormedSpace.exp ((t : ℂ) • Y)) (Formalism.MainNotions.S.dsigW σ w v')⟫_ℂ • T) 0 =
      ⟪a, σ g (Formalism.MainNotions.S.dsigW σ (Y :: w) v')⟫_ℂ • T
    rw [deriv_smul_const hd.differentiableAt, hd.deriv]
end Formalism.L2.SG.Pf.CoefDecay
