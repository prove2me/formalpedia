-- Prove2me | solution 1 for GlobalTheory.ChainModels.labE_embLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:19.126409+00:00
-- url     : https://prove2.me/submissions/f1926b01-73a5-4bed-9bc1-96be566b257e

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_83.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParDualPar
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodParameterFirstSpace
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_b9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParParBLast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainModels
open Finset GlobalTheory.SignedHC GlobalTheory.ContragredientPar
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.ChainModels
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) : labE D.what₂.embLL τ = tauE D τ := by
  ext x
  exact DFunLike.congr_fun D.embE_φ₀ (D.host.sigmaOf (D.eTau τ).1 x)
end GlobalTheory.ChainModels
