-- Prove2me | solution 1 for CrossDiaZero.natSmul_mem_of_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:54:03.761287+00:00
-- url     : https://prove2.me/submissions/18192f65-cf2e-4d21-af29-35500a42a375

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_67.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Common
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix
namespace CrossDiaZero
theorem _root_.solution {E : Type} [Field E] [NumberField E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E))
    (t : ℕ) (ht : (t : E) ≠ 0) (z : Fin n → E) (hz : z ∈ L) (y : Fin n → E)
    (hy : y ∈ L ⊔ Submodule.span (𝓞 E) {(t : E)⁻¹ • z}) : ((t : ℕ) : 𝓞 E) • y ∈ L := by
  obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
  rw [smul_add]
  refine L.add_mem (L.smul_mem _ hl) ?_
  have e : ((t : ℕ) : 𝓞 E) • ((t : E)⁻¹ • z) = z := by
    rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ ht, one_smul]
  rw [smul_comm, e]
  exact L.smul_mem r hz
end CrossDiaZero
