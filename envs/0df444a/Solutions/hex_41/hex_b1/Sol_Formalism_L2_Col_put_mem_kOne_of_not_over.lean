-- Prove2me | solution 1 for Formalism.L2.Col.put_mem_kOne_of_not_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:00:35.977634+00:00
-- url     : https://prove2.me/submissions/b333b03a-8bdd-4fa9-a137-74663e4660b0

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Theorems.hex_9a.hex_47.Thm_Formalism_L2_Col_rll_put_mem_St
import Theorems.hex_65.hex_dd.Thm_Formalism_L2_Col_rll_put_red


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n]
variable {hc n}
variable (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (hST : ∀ P ∈ ST, ¬ IsOver v P) (hSG : ∀ P ∈ SG, ¬ IsOver v P)
    {g : GL (Fin n) (E ⊗[F] v.adicCompletion F)} (hU : rll_put n v g ∈ UAd hc n)
    (hg : g ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n))) : rll_put n v g ∈ K1 hc n ST SG := by
  have hS := rll_put_mem_St n v hg
  have hJ : rll_put n v g ∈ J0 hc n ST := by
    refine ⟨⟨hU, hS⟩, Subgroup.mem_iInf.2 fun P => Subgroup.mem_iInf.2 fun hP => ?_⟩
    refine ⟨⟨rll_put n v g, hS⟩, ?_, rfl⟩
    show redAt 1 P ⟨rll_put n v g, hS⟩ ∈ mirab (kP P) n
    rw [rll_put_red n v g hS P (hST P hP)]
    exact one_mem _
  refine ⟨⟨_, hJ⟩, MonoidHom.mem_ker.2 ?_, rfl⟩
  funext w
  exact rll_put_red n v g hS w.1 (hSG w.1 w.2)
end Formalism.L2.Col
