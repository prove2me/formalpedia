-- Prove2me | Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOutsideListProd
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivOutsideListProd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T09:11:47.791667+00:00
-- url     : https://prove2.me/theorems/e19775bd-57d7-5392-ae35-5fa26cb9e5cb
-- title:
--   Triv Outside List Prod
-- statement:
--   Definitions and structural lemmas for Triv Outside List Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivOutsideListProd.lean

import Mathlib
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_a8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTrivOutsideLoc
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_fa.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitPlaceWPlGw
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesInjective
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZero
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgHomEqOrConj
import Definitions.hex_2f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockLiftActionOnPrincipalCongruenceFixedVectors
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting GlobalTheory.CenFrame
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LiftStandardGroup
open ReciprocityTheory.Aut
def bz (r n p : ℕ) (γ : GL (Fin r) (ZMod p)) : Matrix (Fin n) (Fin n) ℤ := fun a b =>
  if hab : a.val < r ∧ b.val < r then
    ((((γ : Matrix (Fin r) (Fin r) (ZMod p)) ⟨a.val, hab.1⟩ ⟨b.val, hab.2⟩).val : ℕ) : ℤ)
  else if a = b then 1 else 0
section Local
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end Local
end GlobalTheory.LiftStandardGroup
end
namespace GlobalTheory.LiftStandardGroup
open ReciprocityTheory.Aut
section Local2
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end Local2
end GlobalTheory.LiftStandardGroup
namespace GlobalTheory.LiftStandardGroup
open ReciprocityTheory.Aut
end GlobalTheory.LiftStandardGroup


