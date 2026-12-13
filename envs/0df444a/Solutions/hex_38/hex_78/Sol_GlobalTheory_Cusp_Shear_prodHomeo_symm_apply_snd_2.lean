-- Prove2me | solution 2 for GlobalTheory.Cusp.Shear.prodHomeo_symm_apply_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:34:47.398077+00:00
-- url     : https://prove2.me/submissions/25414732-1e69-41da-a731-3c9a4696ebba

import Mathlib
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdHomeoSymmApplySnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Shear
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N N' : Subgroup G}
  {V : Type} [AddCommGroup V] [TopologicalSpace V] {s : V → G} {π : N → V}
theorem solution (hle : N' ≤ N) (hs : ∀ v, s v ∈ N) (hsc : Continuous s)
    (hπc : Continuous π) (hπmul : ∀ a b : N, π (a * b) = π a + π b)
    (hπs : ∀ (a : N) (v : V), (a : G) = s v → π a = v) (hker : ∀ a : N, π a = 0 ↔ (a : G) ∈ N') (n : N) :
    ((prodHomeo hle hs hsc hπc hπmul hπs hker).symm n).2 = π n := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold prodHomeo; try unfold symm; first | fun_prop | continuity | measurability | simp_all | aesop)
