-- Prove2me | Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:11.963778+00:00
-- url     : https://prove2.me/theorems/24e17c9f-515d-5ed8-878d-697b689e7019
-- title:
--   Product Local Densities Adele Character
-- statement:
--   Definitions and structural lemmas for Product Local Densities Adele Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ProductLocalDensitiesAdeleCharacter.lean

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndexStatement
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscrStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEqStandardAdeleCharRationalDilateStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInvStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
noncomputable section
namespace GlobalTheory.LocalDensityProduct
variable {F : Type} [Field F] [NumberField F]
def colonV (v : HeightOneSpectrum (𝓞 F)) (c : Fv F v) : AddSubgroup (Fv F v) :=
  (intV F v).comap (AddMonoidHom.mulRight c)
end GlobalTheory.LocalDensityProduct
end


