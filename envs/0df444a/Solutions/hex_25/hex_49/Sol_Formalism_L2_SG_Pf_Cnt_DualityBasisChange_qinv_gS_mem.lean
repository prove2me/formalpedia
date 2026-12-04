-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.qinv_gS_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:25.336893+00:00
-- url     : https://prove2.me/submissions/c403678b-20a7-4634-8f65-abc88abfd39a

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_d3.hex_22.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_q_eq_ell
import Theorems.hex_78.hex_3e.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_typed_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (hA : ∀ p, Agree δ M p) (p : PlF D) {g : Loc.SplitG (M p).L} (hs : (M p).split = some g) :
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) * (D.s.atP p).ιE ((Lat.gS D : ℕ) : D.host.E)
      ∈ (M p).L.O := by
  have hq0 : (g.q : (D.s.atP p).Fp) ≠ 0 := by
    intro h
    apply g.q_irr.ne_zero
    exact Subtype.ext h
  have hℓ : ((Loc.resChar p : ℕ) : (D.s.atP p).Fp) ≠ 0 := by
    rw [← q_eq_ell hA p hs]
    exact hq0
  obtain ⟨h1, -, -⟩ := typed_cases hA p hs
  rw [q_eq_ell hA p hs, ← h1, Nat.cast_mul, map_mul, map_natCast, map_natCast,
    ← map_natCast (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep) (Loc.resChar p), ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hℓ, map_one, one_mul]
  exact natCast_mem _ _
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
