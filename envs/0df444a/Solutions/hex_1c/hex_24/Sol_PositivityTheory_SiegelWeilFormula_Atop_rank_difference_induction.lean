-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Atop.rank_difference_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:07:05.536795+00:00
-- url     : https://prove2.me/submissions/7965f339-8e7b-45d1-b187-323941998c51

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_b6.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockVacuumBounds_MainLe
import Theorems.hex_d9.hex_06.Thm_PositivityTheory_SiegelWeilFormula_Atop_LD_n_succ
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Atop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Atop
theorem _root_.solution (hRD : RDEx) (hLD : LDEx) (hVK : VacK) (hPK : PolyKFin) (hEq : MainEq) (hStep : Step)
    (hVA : VacAll) (k : ℕ) : ∀ d : SD σ, d.m ≤ d.n → d.n - d.m = k → MainC 2 d := by
  have hCV : ∀ (d : SD σ) (R : RD d) (c : ℂ), MainC c d → MainV c R := by
    intro d R c hC Φ hΦ hv x
    exact hC Φ (hPK F E σ d R Φ hΦ ((hVK F E σ d R).2.1 hv)) x
  have key : ∀ k' : ℕ, ∀ d : SD σ, d.m ≤ d.n → d.n - d.m = k' → ∀ R : RD d, MainV 2 R := by
    intro k'
    induction k' with
    | zero =>
      intro d h1 h2 R
      exact hCV d R 2 (hEq F E σ d (by omega))
    | succ k' ih =>
      intro d h1 h2 R
      have hm := d.ok.hm
      obtain ⟨L⟩ := hLD F E σ d (by omega)
      obtain ⟨R'⟩ := hRD F E σ L.sd
      have hn := LD.n_succ L
      refine hStep F E σ d R L R' (by omega) (ih L.sd ?_ ?_ R')
      · show d.m ≤ L.n
        omega
      · show L.n - d.m = k'
        omega
  intro d h1 h2
  obtain ⟨R⟩ := hRD F E σ d
  exact hVA F E σ d R 2 (key k d h1 h2 R)
end PositivityTheory.SiegelWeilFormula.Atop
