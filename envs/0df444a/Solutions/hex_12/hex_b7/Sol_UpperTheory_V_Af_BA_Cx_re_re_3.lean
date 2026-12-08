-- Prove2me | solution 3 for UpperTheory.V.Af.BA.Cx.re_re
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:02:04.744659+00:00
-- url     : https://prove2.me/submissions/906c41e3-9942-493b-a14c-3ab52e8b7edc

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.Af.BA.Cx
variable {Γ I : Type} [Group Γ] [MulAction Γ I] (K : Cx Γ I)
theorem solution {p q r : ℕ} (f : Fin (p + 1) → Fin (q + 1)) (f' : Fin (q + 1) → Fin (r + 1)) (t : K.Tup r) :
    K.re f (K.re f' t) = K.re (f' ∘ f) t := by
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
  | (try unfold K.re; first | rfl | omega | ring | norm_num | simp_all | grind)
