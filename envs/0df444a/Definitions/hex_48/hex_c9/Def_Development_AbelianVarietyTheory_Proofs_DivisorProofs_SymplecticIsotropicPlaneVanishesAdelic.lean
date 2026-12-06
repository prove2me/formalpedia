-- Prove2me | Definitions.hex_48.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:35:05.257133+00:00
-- url     : https://prove2.me/theorems/48c9c300-0495-5fd2-ba61-e9c8abc0569d
-- title:
--   Symplectic Isotropic Plane Vanishes Adelic
-- statement:
--   Definitions and structural lemmas for Symplectic Isotropic Plane Vanishes Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticIsotropicPlaneVanishesAdelic.lean

import Mathlib
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.MixedLagr
end GlobalTheory.MixedLagr


