-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CoefDecay.dLR_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T17:18:53.589474+00:00
-- url     : https://prove2.me/submissions/06d896bf-8b58-405a-aaf9-4bc5de932455

import Definitions.hex_2c.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecayA
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Theorems.hex_bd.hex_8a.Thm_Formalism_L2_SG_Pf_CoefDecay_hasDeriv_L
import Theorems.hex_42.hex_be.Thm_Formalism_L2_SG_Pf_CoefDecay_Rw_cf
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
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (B.GV k r) σ) {v v' : H}
    (hv : Formalism.MainNotions.S.IsSmoothVec (k := k) (r := r) σ v) (hv' : Formalism.MainNotions.S.IsSmoothVec (k := k) (r := r) σ v')
    (T : Wq →L[ℂ] Wp) :
    ∀ u w : List (B.Mat k r), (∀ X ∈ u, Formalism.MainNotions.S.InLieHpk k r X) → (∀ X ∈ w, Formalism.MainNotions.S.InLieHpk k r X) →
      ∀ g ∈ B.GV k r, B.dLR u w (cf σ v v' T) g = cf σ (Formalism.MainNotions.S.dsigW σ u v) (Formalism.MainNotions.S.dsigW σ w v') T g
  | [], w, _, hw, g, hg => Rw_cf hσ hv' v T w hw g hg
  | X :: u, w, hu, hw, g, hg => by
    have hu' : ∀ Y ∈ u, Formalism.MainNotions.S.InLieHpk k r Y := fun Y hY => hu Y (List.mem_cons_of_mem _ hY)
    have hX : Formalism.MainNotions.S.InLieHpk k r X := hu X List.mem_cons_self
    have hc := PI.ComplexConjugateDerivative.D_congr (E := Wq →L[ℂ] Wp) (b := true) (X := X)
      (fun y hy => solution hσ hv hv' T u w hu' hw y hy) hg hX
    refine (hc : B.LdV X (B.dLR u w (cf σ v v' T)) g =
      B.LdV X (cf σ (Formalism.MainNotions.S.dsigW σ u v) (Formalism.MainNotions.S.dsigW σ w v') T) g).trans ?_
    have hd := hasDeriv_L hσ hv u hu' hX (Formalism.MainNotions.S.dsigW σ w v') hg
    show deriv (fun t : ℝ => ⟪Formalism.MainNotions.S.dsigW σ u v,
      σ (NormedSpace.exp (-((t : ℂ) • X)) * g) (Formalism.MainNotions.S.dsigW σ w v')⟫_ℂ • T) 0 =
      ⟪Formalism.MainNotions.S.dsigW σ (X :: u) v, σ g (Formalism.MainNotions.S.dsigW σ w v')⟫_ℂ • T
    rw [deriv_smul_const hd.differentiableAt, hd.deriv]
end Formalism.L2.SG.Pf.CoefDecay
