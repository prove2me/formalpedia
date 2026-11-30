-- Prove2me | Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscPos
-- name    : ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscPos
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:05:44.150801+00:00
-- url     : https://prove2.me/theorems/bf3c1506-7db0-43ab-8d44-a14c8a5f02da
-- title:
--   Mdisc Pos
-- statement:
--   Definitions and structural lemmas for Mdisc Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/MdiscPos.lean

import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.A
open Matrix Finset
open scoped ComplexOrder
variable {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def pmGmat (w : Fin D → ι → Fin D → ℂ) (g : Fin D → Fin D × ι) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun x a => w (g a).1 (g a).2 x
def pmGram (w : Fin D → ι → Fin D → ℂ) (k : Fin D) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun a b => ∑ r, w k r a * star (w k r b)
def pmWt (g : Fin D → Fin D × ι) : ℝ :=
  if univ.image (fun a => (g a).1) = univ then 1 else 0
end ReciprocityTheory.AnForm.A


