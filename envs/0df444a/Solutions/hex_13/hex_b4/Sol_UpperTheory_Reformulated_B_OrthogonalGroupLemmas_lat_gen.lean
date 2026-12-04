-- Prove2me | solution 1 for UpperTheory.Reformulated.B.OrthogonalGroupLemmas.lat_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:35:36.719966+00:00
-- url     : https://prove2.me/submissions/383679b3-3acf-471d-915d-15883cca046e

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_94.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClosureSpanCoefficients
import Definitions.hex_72.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrthogonalGroupLemmas
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ac.hex_f4.Thm_UpperTheory_closure_span_coefficients


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.OrthogonalGroupLemmas
theorem _root_.solution :
    ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [NumberField E] [inst_4 : Algebra F E]
      {n : ℕ} {Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n},
      Submodule.IsLattice E Y.L →
        ∃ (m : ℕ) (x : Fin m → ↥Y.L),
          Submodule.span ℤ (Set.range x) = ⊤ ∧
            ∀ (z : Fin n → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E),
              z ∈ GlobalTheory.ThK.latHat Y ↔
                ∃ (a : Fin m → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F),
                  (∀ (i : Fin m), a i ∈ UpperTheory.Reformulated.B.OrthogonalGroupLemmas.Oh F) ∧ ∑ i : Fin m, a i • GlobalTheory.ThK.incV F (↑(x i) : Fin n → E) = z := by
  intro F E _ _ _ _ _ n Y hL
  have h1 : Module.Finite (NumberField.RingOfIntegers E) Y.L := Module.Finite.iff_fg.2 hL.fg
  have h2 : Module.Finite ℤ Y.L := Module.Finite.trans (NumberField.RingOfIntegers E) Y.L
  obtain ⟨m, x, hx⟩ := Module.Finite.exists_fin (R := ℤ) (M := Y.L)
  refine ⟨m, x, hx, fun z => ?_⟩
  let f : Y.L →+ (Fin n → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E) :=
    { toFun := fun l => GlobalTheory.ThK.incV F (l : Fin n → E)
      map_zero' := funext fun _ => map_zero (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := F) (E := E) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F))
      map_add' := fun a b => funext fun i =>
        map_add (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (F := F) (E := E) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F)) (a.1 i) (b.1 i) }
  have hs : GlobalTheory.ThK.latHat Y = AddSubgroup.closure
      {z | ∃ a ∈ UpperTheory.Reformulated.B.OrthogonalGroupLemmas.Oh F, ∃ l : Y.L, z = a • f l} := by
    unfold GlobalTheory.ThK.latHat
    congr 1
    ext w
    constructor
    · rintro ⟨a, h0, hv, y, hy, rfl⟩
      exact ⟨a, ⟨h0, hv⟩, ⟨y, hy⟩, rfl⟩
    · rintro ⟨a, ⟨h0, hv⟩, y, rfl⟩
      exact ⟨a, h0, hv, y.1, y.2, rfl⟩
  rw [hs]
  exact UpperTheory.closure_span_coefficients (UpperTheory.Reformulated.B.OrthogonalGroupLemmas.Oh F) f x hx z
end UpperTheory.Reformulated.B.OrthogonalGroupLemmas
