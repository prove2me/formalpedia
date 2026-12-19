-- Prove2me | Definitions.hex_05.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BottomFourierCoeffHeisenbergExpansion
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BottomFourierCoeffHeisenbergExpansion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:35:40.357256+00:00
-- url     : https://prove2.me/theorems/05d16271-7dda-538e-8c3b-752ce7042296
-- title:
--   Bottom Fourier Coeff Heisenberg Expansion
-- statement:
--   Definitions and structural lemmas for Bottom Fourier Coeff Heisenberg Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/BottomFourierCoeffHeisenbergExpansion.lean

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelAlgebraicExpansion
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelAlgebraicExpansionStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx MeasureTheory
noncomputable section
namespace GlobalTheory.AlgWave
open GlobalTheory.PlaceModel
variable {G : Type} [AddCommGroup G]
variable {χ : G → G → ℂ} {X Y L L' : AddSubgroup G}
end GlobalTheory.AlgWave
namespace GlobalTheory.AlgWave
open GlobalTheory.PlaceModel
variable {G : Type} [AddCommGroup G] {χ : G → G → ℂ} {X Y L L' : AddSubgroup G}
end GlobalTheory.AlgWave
namespace GlobalTheory.BotFourier
open GlobalTheory.PlaceModel GlobalTheory.AlgWave GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {D : D7}
end GlobalTheory.BotFourier
namespace GlobalTheory.BotFourier
open GlobalTheory.PlaceModel GlobalTheory.AlgWave
end GlobalTheory.BotFourier
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx MeasureTheory
end


