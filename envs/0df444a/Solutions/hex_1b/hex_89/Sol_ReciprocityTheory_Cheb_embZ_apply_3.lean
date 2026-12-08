-- Prove2me | solution 3 for ReciprocityTheory.Cheb.embZ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:33.097215+00:00
-- url     : https://prove2.me/submissions/0039ca1e-0236-4031-8225-9b82b1cb923c

import Definitions.hex_00.hex_1b.Def_ReciprocityTheory_Chebotarev_Ucoord
import Definitions.hex_6e.hex_fd.Def_ReciprocityTheory_Chebotarev_DiscreteTopologyLatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.Units
open scoped Classical
open ReciprocityTheory ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]
theorem solution (α : 𝓞 E) : embZ α = mixedEmbedding E (α : E) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
