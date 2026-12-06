-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.res_vac
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:24:31.277137+00:00
-- url     : https://prove2.me/submissions/bd3c31b7-23b2-4047-8a79-63d9abdaa0b1

import Definitions.hex_38.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_VacCut
import Definitions.hex_92.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_FrameLin
import Definitions.hex_57.hex_30.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ContinuousIns
import Theorems.hex_a0.hex_92.Thm_PositivityTheory_SiegelWeilFormula_Avac_SB_ins
import Theorems.hex_8a.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Avac_res_vg
import Theorems.hex_dd.hex_b8.Thm_PositivityTheory_SiegelWeilFormula_Avac_vg_mem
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
theorem solution (R : RD d) (R' : RD L.sd) {f : Mx F E d.m d.n → ℂ} (hf : f ∈ R.vac) : resL L f ∈ R'.vac := by
  have : R.vac ≤ R'.vac.comap (resL L) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    show resL L (vg R g) ∈ R'.vac
    have e : resL L (vg R g) = vg R' (fun z => g (ins L z)) := res_vg L R R' g
    rw [e]
    exact vg_mem R' (SB_ins L hg)
  exact this hf
