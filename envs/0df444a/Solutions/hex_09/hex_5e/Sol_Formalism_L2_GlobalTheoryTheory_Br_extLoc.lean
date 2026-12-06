-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.extLoc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:08.197831+00:00
-- url     : https://prove2.me/submissions/a6de3024-191f-46c1-9155-4ac2b53e19f7

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
import Theorems.hex_7c.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_Br_extB_mem
import Theorems.hex_b9.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_Br_extV_fT
import Theorems.hex_c4.hex_27.Thm_Formalism_L2_GlobalTheoryTheory_Br_extV_level
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
theorem solution (Tf : FormsTiedSym D u Ch chOf) (κ : Tf.clsP.lev.U)
    (G : GL (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] (FiniteAdeleRing (𝓞 D.host.F) D.host.F)))
    (hE : IsExt D Tf.til.z0 (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) κ.1.1 G.1)
    (v : HeightOneSpectrum (𝓞 D.host.F)) :
    bc (prV (E := D.host.E) v) G ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.Uloc v := by
  by_cases hv : v ∈ badG D
  · obtain ⟨i, hi⟩ : ∃ i : Fin 2, (D.host.g i : 𝓞 D.host.F) ∈ v.asIdeal := by
      rcases hv with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    exact extB_mem Tf κ G hE i v hi
  · by_cases hT : ((D.mem u).A.T : 𝓞 D.host.F) ∈ v.asIdeal
    · rw [(Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.UlocAlt v hT]
      exact Subgroup.mem_inf.mpr ⟨extV_level Tf κ G hE v, extV_fT Tf κ G hE v hT⟩
    · rw [(Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.Uloc_hyp v hv hT]
      exact extV_level Tf κ G hE v
