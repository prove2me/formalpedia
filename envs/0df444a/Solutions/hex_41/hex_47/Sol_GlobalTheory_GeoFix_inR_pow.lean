-- Prove2me | solution 1 for GlobalTheory.GeoFix.inR_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:44.811915+00:00
-- url     : https://prove2.me/submissions/b38f8997-1f18-4b32-a63b-939dbc899bd6

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_c5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCombinationMulEqReparametrizationImage
import Theorems.hex_af.hex_86.Thm_GlobalTheory_GeoFix_inR_mul
import Theorems.hex_75.hex_19.Thm_GlobalTheory_GeoFix_inR_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
open GlobalTheory GlobalTheory.GeoFix
namespace GlobalTheory.GeoFix
theorem _root_.solution {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
    {ψ : O0 p →+* Ω} {x : Ω} (hx : InR ψ x) (k : ℕ) : InR ψ (x ^ k) := by
  induction k with
  | zero => simpa using inR_psi ψ 1
  | succ k ih => rw [pow_succ]; exact inR_mul ih hx
end GlobalTheory.GeoFix
