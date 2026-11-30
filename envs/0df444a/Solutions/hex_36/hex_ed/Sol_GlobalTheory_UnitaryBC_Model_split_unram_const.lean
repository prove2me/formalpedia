-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.Model.split_unram_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:33.468942+00:00
-- url     : https://prove2.me/submissions/b643760b-fa66-479d-be28-00a346eda549

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_82.hex_5f.Thm_GlobalTheory_UnitaryBC_Model_equiv_triv
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_UnitaryBC_Model_compAlong_triv
import Theorems.hex_25.hex_1f.Thm_GlobalTheory_UnitaryBC_Model_spherical_triv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnitaryBC.Model
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) :
    IsCompAlong (constU E n) (locU n w) ((cLoc w).comp (locU n w).subtype)
        (locProd (N := fun _ : Fin 1 => n) (sum_one n) w fun _ => SmIrr.triv _) ∧
      GlobalTheory.LGrp.IsSpherical (locProd (N := fun _ : Fin 1 => n) (sum_one n) w fun _ => SmIrr.triv _) (GlobalTheory.LFun.KGL w n) :=
  (equiv_triv w).elim fun e => ⟨compAlong_triv e _ _, spherical_triv e _⟩
end GlobalTheory.UnitaryBC.Model
