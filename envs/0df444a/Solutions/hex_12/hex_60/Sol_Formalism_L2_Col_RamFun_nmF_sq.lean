-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.nmF_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:39:08.574628+00:00
-- url     : https://prove2.me/submissions/d1bd6310-1819-4a34-9141-b6a6918c78e7

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_8f.hex_93.Thm_Formalism_L2_Col_RamFun_trl_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution (i : ι) : nmF K M (G := G) i * nmF K M i = (Fintype.card (G i) : K) • nmF K M i := by
  have key : ∀ g : G i, nmF K M (G := G) i * trl K M (Pi.mulSingle i g) = nmF K M i := by
    intro g
    show (∑ h : G i, trl K M (Pi.mulSingle i h)) * trl K M (Pi.mulSingle i g) =
      ∑ h : G i, trl K M (Pi.mulSingle i h)
    rw [Finset.sum_mul]
    simp_rw [trl_mul, ← Pi.mulSingle_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl
  calc nmF K M (G := G) i * nmF K M i = ∑ g : G i, nmF K M (G := G) i * trl K M (Pi.mulSingle i g) := by
        rw [← Finset.mul_sum]; rfl
    _ = ∑ _g : G i, nmF K M (G := G) i := Finset.sum_congr rfl fun g _ => key g
    _ = (Fintype.card (G i) : K) • nmF K M i := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
end Formalism.L2.Col.RamFun
