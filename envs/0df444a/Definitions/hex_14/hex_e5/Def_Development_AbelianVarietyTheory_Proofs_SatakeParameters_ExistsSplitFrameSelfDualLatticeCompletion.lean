-- Prove2me | Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:59.872161+00:00
-- url     : https://prove2.me/theorems/14e5aa05-ddc0-5a35-994d-04bf83ba9366
-- title:
--   Exists Split Frame Self Dual Lattice Completion
-- statement:
--   Definitions and structural lemmas for Exists Split Frame Self Dual Lattice Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitFrameSelfDualLatticeCompletion.lean

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_e8.hex_9c.Thm_GlobalTheory_IdemModTwo_inF_finPart
import Theorems.hex_7b.hex_0d.Thm_GlobalTheory_IdemModTwo_inF_tmul
import Theorems.hex_1a.hex_be.Thm_GlobalTheory_SplitHeckeLabel_exists_local_lattice
import Theorems.hex_0e.hex_18.Thm_GlobalTheory_SplitHeckeLabel_mul_mem_intA
import Theorems.hex_00.hex_40.Thm_GlobalTheory_SplitHeckeLabel_smul_mem_latHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitFrame
open GlobalTheory.IdemModTwo (fj inF inF_finPart inF_tmul)
open GlobalTheory.SplitHeckeLabel (exists_local_lattice smul_mem_latHat mul_mem_intA intA)
variable {D : D7}
end GlobalTheory.SplitFrame
end


