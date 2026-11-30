-- Prove2me | Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:14.107534+00:00
-- url     : https://prove2.me/theorems/4204807f-95a1-5e6f-a43b-86da91c827df
-- title:
--   Eventually Integral Matrix Units At Places
-- statement:
--   Definitions and structural lemmas for Eventually Integral Matrix Units At Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_2e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAllStatement
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulMemSpan
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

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
namespace GlobalTheory.OrbFinAf.MatrixUnits₂
end GlobalTheory.OrbFinAf.MatrixUnits₂
namespace GlobalTheory.OrbFinAf.MatrixUnits₂
open Rat.HeightOneSpectrum
def theta (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p) [Fact (primesEquiv v.1 : ℕ).Prime] :
    ℚ_[(primesEquiv v.1 : ℕ)] ⊗[ℚ] G.C ≃ₐ[ℚ] Qv v ⊗[ℚ] G.C :=
  Algebra.TensorProduct.congr (adicCompletion.padicEquiv v.1).symm.toAlgEquiv AlgEquiv.refl
end GlobalTheory.OrbFinAf.MatrixUnits₂
namespace GlobalTheory.OrbFinAf.MatrixUnits₂
open Rat.HeightOneSpectrum GlobalTheory.LKInvGood
end GlobalTheory.OrbFinAf.MatrixUnits₂


