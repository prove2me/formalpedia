-- Prove2me | Definitions.hex_a4.hex_ef.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Homotopy
-- name    : GroundTheory_ProfiniteCohomology_MackeyFormula_Homotopy
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:09.535377+00:00
-- url     : https://prove2.me/theorems/a4ef5bbd-605c-561d-8bc9-64284bf51c38
-- title:
--   Homotopy
-- statement:
--   Definitions and structural lemmas for Homotopy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/Homotopy.lean

import Mathlib
import Definitions.hex_01.hex_9b.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Cohomology
import Definitions.hex_f4.hex_6e.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConjHomotopy
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Theorems.hex_c1.hex_aa.Thm_GroundTheory_ProfCoh_cochainsMapAlong_comp
import Theorems.hex_be.hex_24.Thm_GroundTheory_ProfCoh_cochainsMapAlong_congr
import Theorems.hex_c6.hex_c5.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id_eq_cochainsMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (V : OpenSubgroup G) (ι : H →ₜ* G) (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N]
noncomputable def shapiroCochains :
    cochainsComplex (Rep.coind (V : Subgroup G).subtype N) ⟶ cochainsComplex N :=
  cochainsMapAlong (V : Subgroup G).subtype (continuous_subgroup_subtype _)
    (coindEvalOne (V : Subgroup G) N)
noncomputable def mackeyCochainsMap (x : G) :
    cochainsComplex (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N)) ⟶
      cochainsComplex (mackeyRep (V : Subgroup G) ι.toMonoidHom N x) :=
  cochainsMap (mackeyProj (V : Subgroup G) ι.toMonoidHom N x) ≫
    cochainsMapAlong (mackeySubgroup (V : Subgroup G) ι.toMonoidHom x).subtype
      (continuous_subgroup_subtype _)
      (coindEvalOne (mackeySubgroup (V : Subgroup G) ι.toMonoidHom x)
        (mackeyRep (V : Subgroup G) ι.toMonoidHom N x))
theorem innerConj_comp_mackeyCochainsMap (x : G) :
    cochainsMapAlong (innerConjHom x⁻¹) (continuous_innerConjHom x⁻¹)
        (innerConjMor (Rep.coind (V : Subgroup G).subtype N) x⁻¹) ≫
      cochainsMapAlong ι.toMonoidHom (continuous_toMonoidHom ι)
        (𝟙 (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N))) ≫
      mackeyCochainsMap V ι N x =
    shapiroCochains V N ≫ cochainsMapAlong (mackeyConj (V : Subgroup G) ι.toMonoidHom x)
      (continuous_toMonoidHom (mackeyConjₜ V ι x)) (𝟙 _) := by
  rw [mackeyCochainsMap, ← cochainsMapAlong_id_eq_cochainsMap, shapiroCochains]
  rw [← cochainsMapAlong_comp, ← cochainsMapAlong_comp, ← cochainsMapAlong_comp]
  refine Eq.trans ?_ (cochainsMapAlong_comp _ _ _ _ _ _)
  refine cochainsMapAlong_congr _ _ _ _ ?_ (fun f => ?_)
  · ext h
    change x⁻¹⁻¹ * ι.toMonoidHom (h : H) * x⁻¹ = x * ι.toMonoidHom (h : H) * x⁻¹
    rw [inv_inv]
  · change f.1 (x * ι.toMonoidHom 1 * x⁻¹) = f.1 1
    rw [map_one, mul_one, mul_inv_cancel]
noncomputable def mackeyHomotopy (x : G) :
    Homotopy (shapiroCochains V N ≫ cochainsMapAlong (mackeyConj (V : Subgroup G) ι.toMonoidHom x)
        (continuous_toMonoidHom (mackeyConjₜ V ι x)) (𝟙 _))
      (cochainsMapAlong ι.toMonoidHom (continuous_toMonoidHom ι)
          (𝟙 (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N))) ≫
        mackeyCochainsMap V ι N x) :=
  (Homotopy.ofEq (innerConj_comp_mackeyCochainsMap V ι N x).symm).trans
    ((conjHomotopy (Rep.coind (V : Subgroup G).subtype N) x⁻¹).compRightId _)
end GroundTheory.ProfCoh


