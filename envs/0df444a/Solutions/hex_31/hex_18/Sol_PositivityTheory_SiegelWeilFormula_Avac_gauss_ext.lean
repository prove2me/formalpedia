-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.gauss_ext
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:48:05.305815+00:00
-- url     : https://prove2.me/submissions/356e25ff-a04b-429f-83cb-fd0d0ddfda94

import Definitions.hex_38.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_VacCut
import Definitions.hex_92.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_FrameLin
import Definitions.hex_57.hex_30.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ContinuousIns
import Theorems.hex_d8.hex_c2.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_h___78b71bb538d8
import Theorems.hex_cc.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_Avac_choose_em
import Theorems.hex_a2.hex_ab.Thm_PositivityTheory_SiegelWeilFormula_Avac_norm_frame_eq
import Theorems.hex_7e.hex_a9.Thm_PositivityTheory_SiegelWeilFormula_Avac_sum_loc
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)
theorem solution (R : RD d) (R' : RD L.sd) (w : InfinitePlace F) (X' : Mx F E d.m L.n) :
    fP 1 (R.loc w (ext L X')) = fP 1 (R'.loc w X') := by
  suffices key : ∑ a, ∑ i, ‖R'.loc w X' a i‖ ^ 2 = ∑ a, ∑ i, ‖R.loc w (ext L X') a i‖ ^ 2 by
    simp only [fP, gs, key, evX, map_one]
  rw [sum_loc, sum_loc]
  refine Fintype.sum_of_injective L.em L.inj _ _ (fun i hi => ?_) (fun j => ?_)
  · have h : ¬ ∃ j, L.em j = i := fun ⟨j, hj⟩ => hi ⟨j, hj⟩
    have : (fun b => d.cw w (ext L X') b i) = 0 := by
      funext b
      simp only [SD.cw, ext, Matrix.map_apply, dif_neg h, map_zero, Pi.zero_apply]
    simp [this]
  · have h : ∃ j', L.em j' = L.em j := ⟨_, rfl⟩
    have e : (fun b => d.cw w (ext L X') b (L.em j)) = fun b => L.sd.cw w X' b j := by
      funext b
      simp only [SD.cw, ext, Matrix.map_apply, dif_pos h, choose_em L j h]
    rw [e]
    exact norm_frame_eq d.ok.hm (d.A.J.map (d.B.emb w).1) (R'.fr w) (R.fr w) R'.ζ R.ζ (R'.sg w) (R.sg w) (hζ' R')
      (hζ' R) (R'.hfr w) (R.hfr w) _
