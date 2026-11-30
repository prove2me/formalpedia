-- Prove2me | Definitions.hex_f5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedSubgroupOfIndefiniteUnitaryEqMaximalCompa
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedSubgroupOfIndefiniteUnitaryEqMaximalCompa
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T05:17:32.980948+00:00
-- url     : https://prove2.me/theorems/f5ad92eb-1190-5abe-8a0d-1e1a54a845d0
-- title:
--   Bounded Subgroup Of Indefinite Unitary Eq Maximal Compa
-- statement:
--   Definitions and structural lemmas for Bounded Subgroup Of Indefinite Unitary Eq Maximal Compa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BoundedSubgroupOfIndefiniteUnitaryEqMaximalCompa.lean

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_2b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormEigenvalueLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
open Matrix
namespace GlobalTheory.BoundedUnitary
end GlobalTheory.BoundedUnitary


