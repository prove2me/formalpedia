-- Prove2me | solution 1 for GlobalTheory.TwLat.Unimod.invT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:52:24.687075+00:00
-- url     : https://prove2.me/submissions/b06cff37-eeb9-47e3-8a44-5ab25c3dd428

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
import Theorems.hex_13.hex_fc.Thm_P2M_GlobalTheory_TwLat_Unimod_mem_GLint_iff__4f9a02e9ae6f
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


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
namespace GlobalTheory.TwLat.Unimod
theorem _root_.solution {L : Type} [Field L] (O : Subring L) {a : ℕ} {x : GL (Fin a) L} (hx : x ∈ GLint (Fin a) O) :
    invT a L x ∈ GLint (Fin a) O := by
  rw [mem_GLint_iff'] at hx ⊢
  refine ⟨fun i j => hx.2 j i, fun i j => ?_⟩
  rw [← map_inv]
  change ((x⁻¹)⁻¹).val j i ∈ O
  rw [inv_inv]
  exact hx.1 j i
end GlobalTheory.TwLat.Unimod
