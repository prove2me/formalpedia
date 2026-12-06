-- Prove2me | Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCuspSpaceFiniteDimOfHarishChandra
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCuspSpaceFiniteDimOfHarishChandra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:12:36.587934+00:00
-- url     : https://prove2.me/theorems/237c66ef-7d8a-5ce9-841b-3728a608ef66
-- title:
--   Theta Chain Cusp Space Finite Dim Of Harish Chandra
-- statement:
--   Definitions and structural lemmas for Theta Chain Cusp Space Finite Dim Of Harish Chandra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainCuspSpaceFiniteDimOfHarishChandra.lean

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ChainOnto
end


