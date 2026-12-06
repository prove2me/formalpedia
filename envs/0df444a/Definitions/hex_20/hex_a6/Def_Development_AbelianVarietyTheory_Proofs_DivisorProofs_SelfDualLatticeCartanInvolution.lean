-- Prove2me | Definitions.hex_20.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeCartanInvolution
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeCartanInvolution
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:16:29.411707+00:00
-- url     : https://prove2.me/theorems/20a69739-b917-5b94-b865-806775d0f4fd
-- title:
--   Self Dual Lattice Cartan Involution
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Cartan Involution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeCartanInvolution.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_14.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIwasawaOfSmul
import Definitions.hex_a6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnitStatement
import Definitions.hex_a4.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeLocalisedByDifferentStatement
import Definitions.hex_c2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeDetNeZeroStatement
import Definitions.hex_4f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanBasisDoubledGramStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
namespace GlobalTheory.SkewDblIwasawa
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.SkewDblIwasawa
end


