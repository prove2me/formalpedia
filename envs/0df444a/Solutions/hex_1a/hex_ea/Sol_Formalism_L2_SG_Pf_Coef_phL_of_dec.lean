-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.phL_of_dec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:36.411668+00:00
-- url     : https://prove2.me/submissions/6bdd2775-ce10-4b6b-b890-30481b4d0db2

import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_58.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPh
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Theorems.hex_fc.hex_2c.Thm_Formalism_L2_SG_Pf_Coef_lowUni_of_isLo
import Theorems.hex_ee.hex_20.Thm_Formalism_L2_SG_Pf_Coef_upUni_of_isUp
import Theorems.hex_20.hex_aa.Thm_Formalism_L2_SG_Pf_LocOrbCut_sg_dec_eq
import Theorems.hex_de.hex_57.Thm_Formalism_L2_SG_Pf_LocOrbCut_uLow_lowUni
import Theorems.hex_55.hex_11.Thm_Formalism_L2_SG_Pf_LocOrbCut_uUp_upUni
import Theorems.hex_b0.hex_37.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_low
import Theorems.hex_37.hex_10.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_up
import Theorems.hex_d9.hex_ce.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_modShift_holds
import Theorems.hex_3d.hex_53.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mul_shM
import Theorems.hex_d9.hex_47.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_zAt_eq
import Theorems.hex_ef.hex_31.Thm_Formalism_L2_SG_Pf_PCount_inOrbP_of_orb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.MainNotions.LocalModelPeriodLattices
section Local
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
section Min
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Min
end Local
end Formalism.MainNotions.LocalModelPeriodLattices
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalModelPeriodLattices
section Local
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
section Min
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Min
end Local
end Formalism.MainNotions.LocalModelPeriodLattices
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
theorem solution (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)} {w₀ : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)}
    (hOK : (M p).OK) (hw₀ : modPt δ T T' p w = some w₀) {Y l ρ : MatP D p} (hl : IsLo l) (hρ : IsUp ρ)
    (hY : Y = l * modMat δ T T' p w * ρ) :
    phL M δ T T' p w Y = dfac M δ T T' p w * (M p).psiR (Loc.simpleLow l + Loc.simpleUp ρ) := by
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK (M p) hOK
  have hO : InOrbP δ T T' p w Y := PCount.inOrbP_of_orb hw₀
    ⟨l, ρ, fun a => ⟨hl.1 a, hρ.1 a⟩, fun a b hab => ⟨hl.2 a b hab, hρ.2 a b hab⟩, hY⟩
  obtain ⟨w₁, hw₁, hex⟩ := hO
  rw [hw₀] at hw₁
  obtain rfl := Option.some.inj hw₁
  unfold phL
  rw [hw₀]
  try dsimp only
  rw [dif_pos hex]
  congr 2
  have hmat := modShift_holds δ T T' p w w₀ hw₀
  have e1 := zAt_eq hmat hex.choose
  rw [← hex.choose_spec] at e1
  have e2 : l * w₀.mat * ρ = Y + shM δ T T' p w := by
    rw [hmat, mul_add, add_mul, mul_shM l ρ (last_of_low l hl.1 hl.2) (last_of_up ρ hρ.1 (fun a b h => hρ.2 b a h)), hY]
  unfold zAt at e1
  exact LocOrbCut.sg_dec_eq w₀ l ρ _ _ (lowUni_of_isLo hl) (upUni_of_isUp hρ)
    (LocOrbCut.uLow_lowUni hex.choose.1) (LocOrbCut.uUp_upUni w₀ hex.choose.2) (e1.trans e2.symm)
