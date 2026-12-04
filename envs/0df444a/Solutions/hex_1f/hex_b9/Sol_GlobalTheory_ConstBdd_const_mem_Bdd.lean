-- Prove2me | solution 1 for GlobalTheory.ConstBdd.const_mem_Bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:08:13.303662+00:00
-- url     : https://prove2.me/submissions/e07ca579-4da0-469c-a33c-35333e62ac42

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_77.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstMemBoundedAdeles
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_AdelicU_eventually_absFin_le_one
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.ConstBdd
namespace GlobalTheory.ConstBdd
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type)
    (e : E) : (fun _ : ι => inclR (F := F) (AF F) e) ∈ Bdd F E ι := by
  classical
  set z := inclR (F := F) (AF F) e with hz
  have hfin := Filter.eventually_cofinite.1 (eventually_absFin_le_one (E := E) F z)
  haveI : ∀ w : InfinitePlace F, Fintype (EmbOver E w) := fun w => Fintype.ofFinite _
  let a : InfinitePlace F → ℝ≥0 := fun w => Finset.univ.sup fun τ : EmbOver E w => ‖infEmb τ (compInf F E w z)‖₊
  let S : Finset (Pl F) := hfin.toFinset
  let c : ℝ≥0 := max 1 (max (S.sup fun v => absFin F v (compFin F E v z)) (Finset.univ.sup a))
  refine ⟨S, c, fun _ => ⟨fun v => ?_, fun w τ => ?_⟩⟩
  · split_ifs with hv
    · exact (Finset.le_sup (f := fun v => absFin F v (compFin F E v z)) hv).trans
        (le_max_left _ _ |>.trans (le_max_right _ _))
    · by_contra h
      exact hv (hfin.mem_toFinset.2 h)
  · have h1 : ‖infEmb τ (compInf F E w z)‖₊ ≤ a w :=
      Finset.le_sup (f := fun τ : EmbOver E w => ‖infEmb τ (compInf F E w z)‖₊) (Finset.mem_univ τ)
    have h2 : a w ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ w)
    exact h1.trans (h2.trans ((le_max_right _ _).trans (le_max_right _ _)))
end GlobalTheory.ConstBdd
