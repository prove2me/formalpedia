-- Prove2me | Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:14.14613+00:00
-- url     : https://prove2.me/theorems/5c92ef5a-3788-5ab6-b563-d62bc18a9661
-- title:
--   Leaf Act Sheaf Pf
-- statement:
--   Definitions and structural lemmas for Leaf Act Sheaf Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_0c.hex_43.Thm_LateralTheory_E_LeafUnitActPfAug_aug_map
import Theorems.hex_17.hex_e7.Thm_LateralTheory_E_LeafUnitActPfAug_etale_tate_twist_zero_section_locally_lifts_to_ring_value
import Theorems.hex_ed.hex_da.Thm_LateralTheory_E_LeafUnitActPfAug_etale_tate_twist_zero_sections_eq_locally_of_sheafified_eq
import Theorems.hex_2a.hex_17.Thm_LateralTheory_E_LeafUnitPairPf_sec_eq_of_loc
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
section Basic
variable {R : Type} [CommRing R]
theorem res_comp (F : Shv R) {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U) (y : Sec F U) :
    Sec.res k (Sec.res g y) = Sec.res (k ≫ g) y := by
  change (F.obj.map k.op).hom ((F.obj.map g.op).hom y) = (F.obj.map (k ≫ g).op).hom y
  rw [op_comp, Functor.map_comp]
  rfl
theorem res_smul (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (c : ULift.{1} R) (y : Sec F U) :
    Sec.res g (c • y) = c • Sec.res g y := map_smul (F.obj.map g.op).hom c y
theorem sec_res (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) {V U : Scheme.{0}} (g : V ⟶ U) (x : M.obj Γ(U, ⊤)) :
    Sec.res (F := ofRings R M) g (ofRings.sec M U x) = ofRings.sec M V ((M.map g.appTop).hom x) := by
  have h := congrArg (fun f => f.hom x) ((toSheafify Scheme.etaleTopology.{0} (Scheme.Γ ⋙ M)).naturality g.op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm
theorem glue (F : Shv R) {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology.{0} U)
    (s : ∀ ⦃V : Scheme.{0}⦄ (g : V ⟶ U), S.arrows g → Sec F V)
    (hs : ∀ ⦃V W : Scheme.{0}⦄ (g : V ⟶ U) (hg : S.arrows g) (h : W ⟶ V),
      Sec.res h (s g hg) = s (h ≫ g) (S.downward_closed hg h)) :
    ∃ t : Sec F U, ∀ (V : Scheme.{0}) (g : V ⟶ U) (hg : S.arrows g), Sec.res g t = s g hg := by
  have hsh := F.property (ModuleCat.of (ULift.{1} R) (ULift.{1} R)) S hS
  let x : Presieve.FamilyOfElements (F.obj ⋙ coyoneda.obj (op (ModuleCat.of (ULift.{1} R) (ULift.{1} R)))) S.arrows :=
    fun V g hg => ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ (s g hg))
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W g h hg
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (LinearMap.toSpanSingleton _ _ (s (h ≫ g) _)) 1 = (F.obj.map h.op).hom ((LinearMap.toSpanSingleton _ _ (s g hg)) 1)
    simp only [LinearMap.toSpanSingleton_apply, one_smul]
    exact (hs g hg h).symm
  obtain ⟨t, ht, -⟩ := hsh x hx
  refine ⟨t.hom 1, fun V g hg => ?_⟩
  have h1 := congrArg (fun f => f.hom (1 : ULift.{1} R)) (ht g hg)
  change (F.obj.map g.op).hom (t.hom 1) = (LinearMap.toSpanSingleton _ _ (s g hg)) 1 at h1
  simpa [LinearMap.toSpanSingleton_apply] using h1
end Basic
variable {q : ℕ}
theorem etaleTwistZero_sheafifiedSection_of_ring_restrict {V U : Scheme.{0}} (g : V ⟶ U) (x : (twF q 0).obj Γ(U, ⊤)) :
    Sec.res (F := tw q 0) g (ofRings.sec (twF q 0) U x) = ofRings.sec (twF q 0) V (((twF q 0).map g.appTop).hom x) :=
  sec_res (twF q 0) g x
theorem aug_smul_eq (F : Shv (ZMod q)) {W : Scheme.{0}} (x y : (twF q 0).obj Γ(W, ⊤))
    (h : ofRings.sec (twF q 0) W x = ofRings.sec (twF q 0) W y) (z : Sec F W) :
    aug q Γ(W, ⊤) x • z = aug q Γ(W, ⊤) y • z := by
  apply sec_eq_of_loc
  obtain ⟨S, hS, hP⟩ := etale_tate_twist_zero_sections_eq_locally_of_sheafified_eq q x y h
  refine ⟨S, hS, fun V g hg => ?_⟩
  beta_reduce
  rw [res_smul, res_smul, ← aug_map q g.appTop x, ← aug_map q g.appTop y, hP V g hg]
def Good (F : Shv (ZMod q)) {U : Scheme.{0}} (a : Sec (tw q 0) U) (b t : Sec F U) : Prop :=
  ∀ (V : Scheme.{0}) (g : V ⟶ U) (x : (twF q 0).obj Γ(V, ⊤)), Sec.res g a = ofRings.sec (twF q 0) V x →
    Sec.res g t = aug q Γ(V, ⊤) x • Sec.res g b
theorem good_of_loc (F : Shv (ZMod q)) {U : Scheme.{0}} (a : Sec (tw q 0) U) (b t : Sec F U)
    (h : Loc U fun V g => ∃ x : (twF q 0).obj Γ(V, ⊤), Sec.res g a = ofRings.sec (twF q 0) V x ∧
      Sec.res g t = aug q Γ(V, ⊤) x • Sec.res g b) : Good F a b t := by
  intro V g x hx
  obtain ⟨S, hS, hP⟩ := h
  refine sec_eq_of_loc F _ _ ⟨S.pullback g, Scheme.etaleTopology.pullback_stable g hS, fun W k hk => ?_⟩
  obtain ⟨x', hx', ht⟩ := hP W (k ≫ g) hk
  rw [res_comp, ht, res_smul, res_comp, ← aug_map q k.appTop x]
  apply aug_smul_eq
  rw [← hx', ← res_comp, hx, etaleTwistZero_sheafifiedSection_of_ring_restrict]
theorem good_exists (F : Shv (ZMod q)) {U : Scheme.{0}} (a : Sec (tw q 0) U) (b : Sec F U) : ∃ t, Good F a b t := by
  obtain ⟨S, hS, hP⟩ := etale_tate_twist_zero_section_locally_lifts_to_ring_value q a
  have key : ∀ {V W : Scheme.{0}} (g : V ⟶ U) (h : W ⟶ V) (x : (twF q 0).obj Γ(V, ⊤)) (x' : (twF q 0).obj Γ(W, ⊤)),
      Sec.res g a = ofRings.sec (twF q 0) V x → Sec.res (h ≫ g) a = ofRings.sec (twF q 0) W x' →
      Sec.res h (aug q Γ(V, ⊤) x • Sec.res g b) = aug q Γ(W, ⊤) x' • Sec.res (h ≫ g) b := by
    intro V W g h x x' e1 e2
    rw [res_smul, res_comp, ← aug_map q h.appTop x]
    apply aug_smul_eq
    rw [← etaleTwistZero_sheafifiedSection_of_ring_restrict, ← e1, res_comp, e2]
  obtain ⟨t, ht⟩ := glue F S hS (fun V g hg => aug q Γ(V, ⊤) (hP V g hg).choose • Sec.res g b)
    (fun V W g hg h => key g h _ _ (hP V g hg).choose_spec (hP W (h ≫ g) (S.downward_closed hg h)).choose_spec)
  exact ⟨t, good_of_loc F a b t ⟨S, hS, fun V g hg => ⟨_, (hP V g hg).choose_spec, ht V g hg⟩⟩⟩
def act (F : Shv (ZMod q)) {U : Scheme.{0}} (a : Sec (tw q 0) U) (b : Sec F U) : Sec F U := (good_exists F a b).choose
end LateralTheory.E.LeafActSheafPf


