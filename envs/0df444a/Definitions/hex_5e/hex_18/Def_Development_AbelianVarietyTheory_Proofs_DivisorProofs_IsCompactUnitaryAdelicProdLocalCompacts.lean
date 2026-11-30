-- Prove2me | Definitions.hex_5e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompacts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompacts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:57.73912+00:00
-- url     : https://prove2.me/theorems/5e189747-8e4b-4b29-b5a7-9355aba96e13
-- title:
--   Is Compact Unitary Adelic Prod Local Compacts
-- statement:
--   Definitions and structural lemmas for Is Compact Unitary Adelic Prod Local Compacts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryAdelicProdLocalCompacts.lean

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.OrbFinAf.CompactOrbitVectors
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf.CompactOrbitVectors
namespace GlobalTheory.OrbFinAf.CompactOrbitVectors
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
def basA : Module.Basis (Fin (Module.finrank ℚ G.C)) (AfP p) (AfP p ⊗[ℚ] G.C) :=
  Algebra.TensorProduct.basis (AfP p) (Module.finBasis ℚ G.C)
def tv (v : AwayP p) : AfP p ⊗[ℚ] G.C →+* Qv v ⊗[ℚ] G.C :=
  (Algebra.TensorProduct.map (AfP.eval v) (AlgHom.id ℚ G.C)).toRingHom
end GlobalTheory.OrbFinAf.CompactOrbitVectors
namespace GlobalTheory.OrbFinAf.CompactOrbitVectors
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
end GlobalTheory.OrbFinAf.CompactOrbitVectors
open scoped RestrictedProduct
namespace GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf


