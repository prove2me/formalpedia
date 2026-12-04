-- Prove2me | solution 1 for GlobalTheory.TwLat.Unimod.herm_span_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:54:12.957569+00:00
-- url     : https://prove2.me/submissions/d14b81df-e51d-46a1-93a6-41b89b2cec96

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
import Theorems.hex_b9.hex_3a.Thm_GlobalTheory_TwLat_Unimod_herm_sum_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat
open Formalism.UG
open GlobalTheory.TwLat.Unimod
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K)
namespace GlobalTheory.TwLat.Unimod
theorem _root_.solution {m : ℕ} (v : Fin m → B.A) (β y : B.A) (d : Fin m → K.E) :
    B.herm β y (∑ k, d k • v k) = ∑ k, K.c (d k) * B.herm β y (v k) :=
  herm_sum_smul_right B _ _ _ _ _
end GlobalTheory.TwLat.Unimod
