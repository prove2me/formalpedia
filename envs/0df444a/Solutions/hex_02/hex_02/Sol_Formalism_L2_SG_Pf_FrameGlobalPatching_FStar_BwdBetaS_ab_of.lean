-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.ab_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:38.23555+00:00
-- url     : https://prove2.me/submissions/1c8cb3f9-a4ac-4ffa-a9ff-6c05f431d7d0

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_c6.hex_8b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_indep2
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
theorem solution {TA T' : E} (A : FlagG S r TA) (B₂ : FlagG S r T') {x₁ x₂ Ω₁ Ω₂ : S.V} {a b ρ : E}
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
