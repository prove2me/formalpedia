-- Prove2me | Definitions.hex_e9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdealOfFlatStalkPullback
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdealOfFlatStalkPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:50:51.186233+00:00
-- url     : https://prove2.me/theorems/e9688767-690f-5143-ac83-de56a2338dec
-- title:
--   Mem Ideal Of Flat Stalk Pullback
-- statement:
--   Definitions and structural lemmas for Mem Ideal Of Flat Stalk Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdealOfFlatStalkPullback.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_b1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdComapOfAffine
import Definitions.hex_f4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IInfMapLeMapIInfOfFlatStatement
import Definitions.hex_e6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatComapMapOfOneTmulMemStatement
import Definitions.hex_eb.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdealSheafMapOfAffineCoverPreimageStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdealMapOfGermsAffineSchemeStatement
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpecTensorToPullbackSectionsCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FlatPush
end GlobalTheory.FlatPush


