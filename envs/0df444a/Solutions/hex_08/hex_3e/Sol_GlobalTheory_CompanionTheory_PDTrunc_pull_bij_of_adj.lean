-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDTrunc.pull_bij_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:04:56.449679+00:00
-- url     : https://prove2.me/submissions/690b32eb-634d-4d32-b4ed-5b3b688d5a14

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj
import Theorems.hex_53.hex_52.Thm_CrystallineSemistableComparison_P_coef_upTo
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg
import Theorems.hex_a3.hex_7b.Thm_GlobalTheory_CompanionTheory_CoefUpTo_coef_upTo
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
universe w w' v u v' u'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
namespace GlobalTheory.CompanionTheory.PDTrunc
theorem _root_.solution {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w} R} (m : CH.Mor F F' (RingHom.id R))
    (L : C ⥤ C') (a : L ⊣ m.G)
    (hb : ∀ T, Function.Bijective fun x => m.τ (L.obj T) ((F.map (a.unit.app T)).hom x)) (n : ℕ) :
    Function.Bijective (m.pull n) := by
  let τ : ∀ T, F.obj T →ₗ[R] (L ⋙ F').obj T := fun T => (m.τ (L.obj T)).comp (F.map (a.unit.app T)).hom
  let α : F ⟶ L ⋙ F' :=
    { app := fun T => ModuleCat.ofHom (τ T)
      naturality := fun T T' f => by
        ext x
        change m.τ (L.obj T') ((F.map (a.unit.app T')).hom ((F.map f).hom x)) =
          (F'.map (L.map f)).hom (m.τ (L.obj T) ((F.map (a.unit.app T)).hom x))
        rw [← m.nat]
        have e := a.unit.naturality f
        simp only [Functor.id_map, Functor.comp_map] at e
        have e1 : (F.map (a.unit.app T')).hom ((F.map f).hom x) = (F.map (f ≫ a.unit.app T')).hom x := by
          rw [F.map_comp]; rfl
        have e2 : (F.map (m.G.map (L.map f))).hom ((F.map (a.unit.app T)).hom x) =
            (F.map (a.unit.app T ≫ m.G.map (L.map f))).hom x := by
          rw [F.map_comp]; rfl
        rw [e1, e2, e]
        rfl }
  have hR := CrystallineSemistableComparison.P.adj F' L m.G a n
  have hα : Function.Bijective ((CH.Mor.ofNatTrans α).pull n) := by
    have h1 := CrystallineSemistableComparison.P.coef_upTo α 1
      (fun T => (CrystallineSemistableComparison.P.upTo_alg (α.app T).hom LinearMap.id 1 1).2.2.2.2.2 (hb T)) n
    rw [one_pow] at h1
    exact (CrystallineSemistableComparison.P.upTo_alg _ LinearMap.id 1 1).2.2.2.2.1 h1
  have key : ∀ x, (CH.Mor.restrict F' L).pull n (m.pull n x) = (CH.Mor.ofNatTrans α).pull n x := by
    intro x
    have h1 := (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) m (CH.Mor.restrict F' L) n x).1
    have h2 := CrystallineSemistableComparison.P.prism (CH.Mor.ofNatTrans α) (m.comp (σ'' := RingHom.id R) (CH.Mor.restrict F' L)) a.unit
      (fun T x => rfl) n x
    rw [h2, h1]
  have hc : (CH.Mor.restrict F' L).pull n ∘ m.pull n = (CH.Mor.ofNatTrans α).pull n := funext key
  have := hR
  exact (Function.Bijective.of_comp_iff' hR _).1 (hc ▸ hα)
end GlobalTheory.CompanionTheory.PDTrunc
