-- Prove2me | solution 3 for Formalism.MainNotions.PlaneGram.TwistData.emb_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:14:04.75182+00:00
-- url     : https://prove2.me/submissions/26f73b04-a752-4298-9d5f-53120fd07a02

import Definitions.hex_5f.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DigitPartMonomial
import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
import Definitions.hex_43.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DdivOnLetterMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K]
open Formalism.MainNotions.PlaneGram.TwistData
variable (D : TwistData K) (p : ℕ)
theorem solution (ρ : D.Tau → Fin D.r → ℕ) (ζ : D.EM) (b : D.Lb) (a : Fin D.r) :
    D.emb p ρ ζ (Sum.inl b, a) = ζ (D.mb b, a) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.emb; try unfold Sum.inl; try unfold D.mb; first | rfl | omega | ring | norm_num | simp_all | grind)
