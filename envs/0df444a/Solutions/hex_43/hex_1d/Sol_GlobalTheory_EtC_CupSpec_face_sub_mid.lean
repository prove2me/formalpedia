-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.face_sub_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:50.755819+00:00
-- url     : https://prove2.me/submissions/4ed91abf-cead-490a-92b5-fb5f13cbf5ae

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_f8.hex_15.Thm_GlobalTheory_EtC_CupSpec_along_along
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_EtC_CupSpec_hom_ext_val
import Theorems.hex_7c.hex_7b.Thm_P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0
import Theorems.hex_45.hex_e5.Thm_P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {N : ℕ} (x : Sx E (N + 1) U) (i : Fin (N + 2)) (j l : ℕ) (h : j + l ≤ N)
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution (i' : Fin (l + 2)) (hi : (i : ℕ) = j + i') :
    (x.face i).sub j l h = (x.sub j (l + 1) (by omega)).face i' := by
  refine (along_along x _ _).trans ((congrArg x.along (hom_ext_val _ _ fun v => ?_)).trans (along_along x _ _).symm)
  rw [sub_δ_val, δ_sub_val]
  split_ifs <;> omega
end GlobalTheory.EtC.CupSpec
