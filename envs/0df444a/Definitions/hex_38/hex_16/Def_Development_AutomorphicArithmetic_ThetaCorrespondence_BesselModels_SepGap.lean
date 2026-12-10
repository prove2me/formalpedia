-- Prove2me | Definitions.hex_38.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SepGap
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SepGap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T15:25:51.614052+00:00
-- url     : https://prove2.me/theorems/3816fd87-feb2-52fb-b3ca-57dc6f67db0c
-- title:
--   Sep Gap
-- statement:
--   Definitions and structural lemmas for Sep Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SepGap.lean

import Mathlib
import Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Definitions.hex_3d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparationLineOfBessel
import Definitions.hex_41.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsBesselFrameOfBesselDatumRealPlaceStatement
import Definitions.hex_39.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharTraceSingleRealPlaceStatement
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselCharacterRealPlaceUnipotentEqTraceStatement
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopLineFromSeparation
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactorisationFromTopLine
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace UpperTheory.Lit.Bur
def IsPosCfg {n m : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (J₀ : Matrix (Fin m) (Fin m) ℂ) (z : Fin n → ℂ) : Prop :=
  1 ≤ m ∧ (Formalism.QuantumDeterminants.herm J z z).re < 0 ∧ ∀ x : Fin m → ℂ, x ≠ 0 → 0 < (Formalism.QuantumDeterminants.herm J₀ x x).re
def HasGap {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) : Prop :=
  ∀ τ, Formalism.QuantumDeterminants.IsHCParam (M.lam τ) ∧ ∃ h : ℝ, 120 * (V.rank : ℝ) ^ 3 ≤ h ∧ Formalism.QuantumDeterminants.GapAtLeast (M.ε τ) (M.lam τ) h
section Model
open Matrix GlobalTheory.RealBessel
end Model
section Cfg
open Matrix
open scoped ComplexOrder
variable {D : D7}
end Cfg
end UpperTheory.Lit.Bur
end


