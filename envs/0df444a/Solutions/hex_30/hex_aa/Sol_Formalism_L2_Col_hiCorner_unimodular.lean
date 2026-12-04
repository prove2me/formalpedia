-- Prove2me | solution 1 for Formalism.L2.Col.hiCorner_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:43:13.051011+00:00
-- url     : https://prove2.me/submissions/974d344d-b1d5-4a82-a198-b4be318ff6b7

import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Theorems.hex_a4.hex_bb.Thm_Formalism_L2_Col_hiCorner_memL
import Theorems.hex_01.hex_f8.Thm_Formalism_L2_Col_hiCorner_memR
import Theorems.hex_82.hex_08.Thm_Formalism_L2_Col_hiCorner_inf
import Theorems.hex_8f.hex_27.Thm_Formalism_L2_Col_hiCorner_rel
import Theorems.hex_2c.hex_f2.Thm_Formalism_L2_Col_hiCorner_mem_dual
import Theorems.hex_91.hex_4f.Thm_Formalism_L2_Col_mem_of_smul_mem_of_add_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {α β : 𝓞 E} (hab : α + β = 1) (hα : cO E α = α) (hβ : cO E β = β)
    {N e M : Submodule (𝓞 E) (Sp E n)} (hN : IsUnimodular (hStd E n) N) (hM : IsUnimodular (hStd E n) M)
    (hNe : HiRel α N e) (heM : HiRel β e M) : IsUnimodular (hStd E n) (hiCorner α β M N) := by
  obtain ⟨hr1, hr2⟩ := hiCorner_rel hNe heM
  apply le_antisymm
  · intro x hx
    obtain ⟨h1, h2⟩ := (hiCorner_mem_dual hα hβ hM hN x).1 hx
    have hinf := hiCorner_inf hab M N
    refine mem_of_smul_mem_of_add_eq_one hab ?_ ?_
    · refine mem_of_smul_mem_of_add_eq_one hab (hiCorner_memL α β M N h1) (hinf ⟨M.smul_mem β h1, ?_⟩)
      rw [smul_comm β α x]
      exact N.smul_mem α h2
    · refine mem_of_smul_mem_of_add_eq_one hab (hinf ⟨?_, N.smul_mem α h2⟩) (hiCorner_memR α β M N h2)
      rw [smul_comm α β x]
      exact M.smul_mem β h1
  · intro x hx
    exact (hiCorner_mem_dual hα hβ hM hN x).2 ⟨hr2.1 x hx, hr1.2 x hx⟩
end Formalism.L2.Col
