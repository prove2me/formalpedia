-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.hsInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:01.810387+00:00
-- url     : https://prove2.me/submissions/31c81a32-bd39-4c3d-87a9-e4de757d6a44

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Definitions.hex_a4.hex_61.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSplitPf
import Theorems.hex_70.hex_f2.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsFac
import Theorems.hex_54.hex_f2.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsCancel
import Theorems.hex_d5.hex_f2.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsRS
import Theorems.hex_14.hex_7b.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsRP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {C : Type*} [Category C] [Abelian C] {A B D Q I : CochainComplex C ℤ}
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {r : B ⟶ D} {s : D ⟶ B} {p : D ⟶ Q} (hrs : r ≫ s = 𝟙 _) (hr : r ≫ p = 0)
    (hc : IsColimit (CokernelCofork.ofπ p hr)) (n : ℤ) :
    Function.Injective (cpre (Cocycle.ofHom p) I n n (zero_add n)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := x.mk_surjective
  change CohomologyClass.mk _ = 0 at hx
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)] at hx
  obtain ⟨β, hβ⟩ := hx
  change δ (n - 1) n β = (Cochain.ofHom p).comp x.1 (zero_add n) at hβ
  obtain ⟨γ, hγ⟩ := hsFac hr hc (β - (Cochain.ofHom s).comp ((Cochain.ofHom r).comp β (zero_add _)) (zero_add _))
    (by rw [Cochain.comp_sub, hsRS hrs, sub_self])
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)]
  refine ⟨γ, hsCancel hr hc _ _ ?_⟩
  rw [← δ_ofHom_comp, hγ, δ_sub, δ_ofHom_comp, δ_ofHom_comp, hβ, hsRP hr, Cochain.comp_zero, sub_zero]
end LateralTheory.CohomologicalPurity.TubeCut
