-- Prove2me | solution 1 for GlobalTheory.HLatMove.hLat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:21:41.663759+00:00
-- url     : https://prove2.me/submissions/2a520e4b-a63d-43e1-9294-7ecfc82820ff

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Theorems.hex_42.hex_64.Thm_GlobalTheory_HLatMove_span_move
import Theorems.hex_6e.hex_4b.Thm_GlobalTheory_HLatMove_hLat_eq_span
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_HLatMove_mulVec_mem_hat_swap
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HLatMove
variable {D : D7}
namespace GlobalTheory.HLatMove
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    (hΛ : IsSDFrame V β Λ 1) (g h q : Bridge.Gf V) (γE : GL (Fin V.rank) D.host.E)
    (hf : g.1 = Formalism.UG.bc (inclR (F := D.host.F) (Af D.host.F)) γE) (hq : Formalism.UG.bc (swapAE D) q.1 ∈ St β) :
    Bridge.hLat V (g * h * q) = (Bridge.hLat V h).map ((Matrix.mulVecLin γE.1).restrictScalars (𝓞 D.host.E)) := by
  have hfr : IsFrame β Λ := by obtain ⟨c, h, -⟩ := hΛ; exact h
  have hq' : Formalism.UG.bc (swapAE D) (q.1⁻¹) ∈ St β := by
    rw [MonoidHom.map_inv]; exact (St β).inv_mem hq
  have e : (g * h * q).1 = Formalism.UG.bc (inclR (F := D.host.F) (Af D.host.F)) γE * h.1 * q.1 := hf ▸ rfl
  rw [hLat_eq_span hΛ, hLat_eq_span hΛ, e]
  exact span_move _ γE h.1 q.1 (mulVec_mem_hat_swap hfr hq) (mulVec_mem_hat_swap hfr hq')
end GlobalTheory.HLatMove
