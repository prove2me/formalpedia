-- Prove2me | solution 1 for EFXMultigraph.lemma_E_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:05:50.805572+00:00
-- url     : https://prove2.me/submissions/974add1f-d508-4afe-8da0-64d9736fb424

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical EFXMultigraph

theorem solution {n m : ℕ} (F : FairDivisionInstance n m) (i : Fin n)
    (hi : IsCancelable (F.v i)) (S T Y : Finset (Fin m)) (hST : F.v i T < F.v i S)
    (hY : IsMinimalGreater (F.v i) S T Y) :
    ¬ StronglyEnviesBundle (F.v i) T Y ∧ F.v i T < F.v i Y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, hlt⟩
    exact hY.2 g hg hlt
  · have key : ∀ Z, Relation.ReflTransGen (MinimalGreaterStep (F.v i) T) S Z → F.v i T < F.v i Z := by
      intro Z hZ
      induction hZ with
      | refl => exact hST
      | tail _ hstep _ =>
        obtain ⟨g, _, hlt, rfl⟩ := hstep
        exact hlt
    exact key Y hY.1
