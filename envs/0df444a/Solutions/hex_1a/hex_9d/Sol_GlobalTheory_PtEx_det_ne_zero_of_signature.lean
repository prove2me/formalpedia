-- Prove2me | solution 1 for GlobalTheory.PtEx.det_ne_zero_of_signature
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:28:56.32772+00:00
-- url     : https://prove2.me/submissions/ac0e3404-2d5e-485e-9794-4b79aef29b1b

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_cd.hex_ad.Thm_GlobalTheory_PtEx_det_ne_zero_complex
import Theorems.hex_8a.hex_d3.Thm_GlobalTheory_PtEx_isFrame_map
import Theorems.hex_4c.hex_4f.Thm_GlobalTheory_PtEx_pairM_map
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
open scoped ComplexOrder
variable {n r p : ℕ}
variable {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {T T' : E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {τ : E →+* ℂ}
theorem solution (hτ : ∀ x, τ (σ x) = starRingEnd ℂ (τ x)) (hJ : cT σ J = J)
    (hs : Formalism.UG.HasSignature (J.map τ) p (r + 1)) (hT : 0 ≤ τ T) (hT' : 0 ≤ τ T') (hP : IsFrame σ J T P)
    (hP' : IsFrame σ J T' P') (hG : Gq σ T T' (pairM σ J P' P) ≠ 0) : (pairM σ J P' P).det ≠ 0 := by
  have h := det_ne_zero_complex (J := J.map τ) (by
    conv_rhs => rw [← hJ]
    ext i j
    simp [cT, hτ]) hs hT hT' (isFrame_map hτ hP) (isFrame_map hτ hP') (by
    rw [pairM_map hτ]
    refine fun h => hG ((map_eq_zero τ).1 (Eq.trans ?_ h))
    simp only [Gq, SgAlg.lead, map_sub, map_mul, hτ, RingHom.map_det τ]
    rfl)
  rw [pairM_map hτ] at h
  exact fun e => h ((RingHom.map_det τ _).symm.trans (by rw [e, map_zero]))
