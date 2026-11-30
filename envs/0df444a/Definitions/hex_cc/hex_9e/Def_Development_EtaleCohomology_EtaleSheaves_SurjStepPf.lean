-- Prove2me | Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf
-- name    : Development_EtaleCohomology_EtaleSheaves_SurjStepPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:26.840369+00:00
-- url     : https://prove2.me/theorems/cc9ef954-673f-55f5-9855-1595196d8172
-- title:
--   Surj Step Pf
-- statement:
--   Definitions and structural lemmas for Surj Step Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
namespace LateralTheory.E.SurjStepPf
set_option linter.unusedSimpArgs false
variable {X S : Scheme.{0}}
example (q : ℕ) (E : Spc) (n i : ℤ) : Ht q E n i = H (ZMod q) E (tw q i) n := rfl
@[reassoc] theorem resO_fst (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) : resO p h ≫ pullback.fst p U.ι = pullback.fst p V.ι :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)
@[reassoc] theorem resO_snd (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) :
    resO p h ≫ pullback.snd p U.ι = pullback.snd p V.ι ≫ S.homOfLE h :=
  pullback.lift_snd _ _ _
@[reassoc] theorem fO_fst {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (U : S.Opens) :
    fO f p U ≫ pullback.fst p U.ι = pullback.fst (f ≫ p) U.ι ≫ f :=
  pullback.lift_fst _ _ _
@[reassoc] theorem fO_snd {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (U : S.Opens) :
    fO f p U ≫ pullback.snd p U.ι = pullback.snd (f ≫ p) U.ι :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
theorem resO_comp (p : X ⟶ S) {U V W : S.Opens} (h1 : U ≤ V) (h2 : V ≤ W) :
    resO p h1 ≫ resO p h2 = resO p (h1.trans h2) := by
  apply pullback.hom_ext <;> simp only [Category.assoc, resO_fst, resO_snd, fO_fst, fO_snd, resO_fst_assoc, resO_snd_assoc, fO_fst_assoc, fO_snd_assoc, Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl, Category.comp_id, Category.id_comp]
instance (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) : IsOpenImmersion (resO p h) := by
  have : IsOpenImmersion (resO p h ≫ pullback.fst p U.ι) := by rw [resO_fst]; infer_instance
  exact IsOpenImmersion.of_comp (resO p h) (pullback.fst p U.ι)
theorem range_fst (p : X ⟶ S) (V : S.Opens) : Set.range (pullback.fst p V.ι) = p ⁻¹' (V : Set S) := by
  rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
theorem range_resO (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) :
    Set.range (resO p h) = pullback.fst p U.ι ⁻¹' (p ⁻¹' (V : Set S)) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, resO_fst, ← range_fst]
    exact ⟨w, rfl⟩
  · intro hz
    rw [Set.mem_preimage, ← range_fst] at hz
    obtain ⟨w, hw⟩ := hz
    refine ⟨w, (pullback.fst p U.ι).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, resO_fst, hw]
def phi (p : X ⟶ S) (V W : S.Opens) :
    pullback (resO p (le_sup_left : V ≤ V ⊔ W)) (resO p (le_sup_right : W ≤ V ⊔ W)) ⟶ overO p (V ⊓ W) :=
  IsOpenImmersion.lift (resO p (inf_le_left.trans le_sup_left : V ⊓ W ≤ V ⊔ W))
    (pullback.fst _ _ ≫ resO p le_sup_left) (by
      rintro _ ⟨z, rfl⟩
      rw [range_resO]
      have h1 : (pullback.fst _ _ ≫ resO p (le_sup_left : V ≤ V ⊔ W)) z ∈ Set.range (resO p (le_sup_left : V ≤ V ⊔ W)) :=
        ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩
      have h2 : (pullback.fst _ _ ≫ resO p (le_sup_left : V ≤ V ⊔ W)) z ∈ Set.range (resO p (le_sup_right : W ≤ V ⊔ W)) := by
        rw [pullback.condition]; exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩
      rw [range_resO] at h1 h2
      exact ⟨h1, h2⟩)
@[reassoc] theorem phi_fac (p : X ⟶ S) (V W : S.Opens) :
    phi p V W ≫ resO p (inf_le_left.trans le_sup_left : V ⊓ W ≤ V ⊔ W) = pullback.fst _ _ ≫ resO p le_sup_left :=
  IsOpenImmersion.lift_fac _ _ _
def psi (p : X ⟶ S) (V W : S.Opens) :
    overO p (V ⊓ W) ⟶ pullback (resO p (le_sup_left : V ≤ V ⊔ W)) (resO p (le_sup_right : W ≤ V ⊔ W)) :=
  pullback.lift (resO p inf_le_left) (resO p inf_le_right) (by rw [resO_comp, resO_comp])
theorem fO_res {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) :
    resO (f ≫ p) h ≫ fO f p U = fO f p V ≫ resO p h := by
  apply pullback.hom_ext <;> simp only [Category.assoc, resO_fst, resO_snd, fO_fst, fO_snd, resO_fst_assoc, resO_snd_assoc, fO_fst_assoc, fO_snd_assoc, Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl, Category.comp_id, Category.id_comp]
end LateralTheory.E.SurjStepPf


