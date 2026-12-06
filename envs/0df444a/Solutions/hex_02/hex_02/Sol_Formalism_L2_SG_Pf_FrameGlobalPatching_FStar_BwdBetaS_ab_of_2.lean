-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.ab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:46:37.352965+00:00
-- url     : https://prove2.me/submissions/edb08d0a-fa92-4012-9b24-4ab1a2cd190a

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_c6.hex_8b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_indep2
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
open OmP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
theorem _root_.solution {TA T' : E} (A : FlagG S r TA) (B₂ : FlagG S r T') {x₁ x₂ Ω₁ Ω₂ : S.V} {a b ρ : E}
    (hx₁ : x₁ ∈ A.X) (hx₂ : x₂ ∈ A.X) (hω₂ : Ω₂ - ρ • B₂.z ∈ B₂.X) (hloc : Ω₂ - Ω₁ ∈ A.X)
    (h12 : (x₁ + a • (A.z + TA • Ω₁)) - (x₂ + b • (A.z + TA • Ω₂)) ∈ A.X)
    (hli : LinearIndependent E (Sum.elim A.fvec B₂.fvec)) : a = b := by
  have key : (a - b) • A.z + ((a - b) * TA * ρ) • B₂.z =
      ((x₁ + a • (A.z + TA • Ω₁)) - (x₂ + b • (A.z + TA • Ω₂)) - (x₁ - x₂) + (a * TA) • (Ω₂ - Ω₁)) -
        ((a - b) * TA) • (Ω₂ - ρ • B₂.z) := by
    module
  have hmem : (a - b) • A.z + ((a - b) * TA * ρ) • B₂.z ∈ A.X ⊔ B₂.X := by
    rw [key]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.sub_mem _ h12
      (Submodule.sub_mem _ hx₁ hx₂)) (Submodule.smul_mem _ _ hloc)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hω₂))
  exact sub_eq_zero.1 (indep2 A B₂ hli hmem).1
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
