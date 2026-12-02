-- Prove2me | Definitions.hex_59.hex_94.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiSecRes
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiSecRes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:47.353904+00:00
-- url     : https://prove2.me/theorems/59943ca0-4a18-5aef-95d0-117c7f404f3b
-- title:
--   Phi Sec Res
-- statement:
--   Definitions and structural lemmas for Phi Sec Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PhiSecRes.lean

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_9d.hex_ac.Thm_UpperTheory_Gal_TranscendenceTraces_map_res
import Theorems.hex_43.hex_d9.Thm_UpperTheory_Gal_TranscendenceTraces_res_id
import Theorems.hex_ec.hex_70.Thm_UpperTheory_Gal_TranscendenceTraces_res_res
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
open scoped DirectSum Classical
namespace UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)
def pbm {U' U : Scheme.{0}} (g : U' ⟶ U) (u : U ⟶ S) (u' : U' ⟶ S) (h : g ≫ u = u') : pullback p u' ⟶ pullback p u :=
  pullback.lift (pullback.fst p u') (pullback.snd p u' ≫ g) (by rw [Category.assoc, h, pullback.condition])
@[reassoc (attr := simp)]
theorem pbm_fst {U' U : Scheme.{0}} (g : U' ⟶ U) (u : U ⟶ S) (u' : U' ⟶ S) (h : g ≫ u = u') :
    pbm p g u u' h ≫ pullback.fst p u = pullback.fst p u' := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
theorem pbm_snd {U' U : Scheme.{0}} (g : U' ⟶ U) (u : U ⟶ S) (u' : U' ⟶ S) (h : g ≫ u = u') :
    pbm p g u u' h ≫ pullback.snd p u = pullback.snd p u' ≫ g := pullback.lift_snd _ _ _
abbrev DS (G : Shv R) (U : Scheme.{0}) : Type 1 := ⨁ u : (U ⟶ S), Sec G (pullback p u)
def inc (G : Shv R) {U : Scheme.{0}} (u : U ⟶ S) : Sec G (pullback p u) →ₗ[ULift.{1} R] DS p G U :=
  DirectSum.lof (ULift.{1} R) (U ⟶ S) (fun u => Sec G (pullback p u)) u
theorem DS.hom_ext {G : Shv R} {U : Scheme.{0}} {M : Type 1} [AddCommGroup M] [Module (ULift.{1} R) M]
    {f f' : DS p G U →ₗ[ULift.{1} R] M} (h : ∀ u a, f (inc p G u a) = f' (inc p G u a)) : f = f' :=
  DirectSum.linearMap_ext _ fun u => LinearMap.ext fun a => h u a
theorem inc_congr (G : Shv R) {U : Scheme.{0}} {u u' : U ⟶ S} (h : u' = u) (k : pullback p u' ⟶ pullback p u)
    (h1 : k ≫ pullback.fst p u = pullback.fst p u') (h2 : k ≫ pullback.snd p u = pullback.snd p u')
    (a : Sec G (pullback p u)) : inc p G u' (Sec.res k a) = inc p G u a := by
  subst h
  have : k = 𝟙 _ := pullback.hom_ext (by simpa using h1) (by simpa using h2)
  rw [this, res_id]
def DS.res (G : Shv R) {U' U : Scheme.{0}} (g : U' ⟶ U) : DS p G U →ₗ[ULift.{1} R] DS p G U' :=
  DirectSum.toModule _ _ _ fun u => inc p G (g ≫ u) ∘ₗ (G.obj.map (pbm p g u _ rfl).op).hom
theorem DS.res_inc (G : Shv R) {U' U : Scheme.{0}} (g : U' ⟶ U) (u : U ⟶ S) (u' : U' ⟶ S) (h : g ≫ u = u')
    (a : Sec G (pullback p u)) : DS.res p G g (inc p G u a) = inc p G u' (Sec.res (pbm p g u u' h) a) := by
  subst h
  exact DirectSum.toModule_lof _ _ _
def DS.map {G G' : Shv R} (f : G ⟶ G') (U : Scheme.{0}) : DS p G U →ₗ[ULift.{1} R] DS p G' U :=
  DirectSum.toModule _ _ _ fun u => inc p G' u ∘ₗ (f.hom.app (op (pullback p u))).hom
theorem DS.map_inc {G G' : Shv R} (f : G ⟶ G') {U : Scheme.{0}} (u : U ⟶ S) (a : Sec G (pullback p u)) :
    DS.map p f U (inc p G u a) = inc p G' u (Sec.map f a) := DirectSum.toModule_lof _ _ _
def phiP (G : Shv R) : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R) where
  obj U := ModuleCat.of _ (DS p G U.unop)
  map g := ModuleCat.ofHom (DS.res p G g.unop)
  map_id U := ModuleCat.hom_ext (DS.hom_ext p fun u a => by
    change DS.res p G (𝟙 _) (inc p G u a) = inc p G u a
    rw [DS.res_inc p G _ u _ rfl]
    exact inc_congr p G (Category.id_comp u) _ (by simp) (by simp) a)
  map_comp f g := ModuleCat.hom_ext (DS.hom_ext p fun u a => by
    change DS.res p G (g.unop ≫ f.unop) (inc p G u a) = DS.res p G g.unop (DS.res p G f.unop (inc p G u a))
    rw [DS.res_inc p G _ u _ (Category.assoc _ _ _), DS.res_inc p G f.unop u _ rfl, DS.res_inc p G g.unop _ _ rfl, res_res]
    congr 2
    exact pullback.hom_ext (by simp) (by simp))
def phiPF (R : Type) [CommRing R] : Shv R ⥤ (Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) where
  obj G := phiP p G
  map {G G'} f :=
    { app := fun U => ModuleCat.ofHom (DS.map p f U.unop)
      naturality := fun U V g => ModuleCat.hom_ext (DS.hom_ext p fun u a => by
        change DS.map p f _ (DS.res p G g.unop (inc p G u a)) = DS.res p G' g.unop (DS.map p f _ (inc p G u a))
        rw [DS.res_inc p G _ u _ rfl, DS.map_inc, DS.map_inc, DS.res_inc p G' _ u _ rfl, map_res]) }
  map_id G := NatTrans.ext (funext fun U => ModuleCat.hom_ext (DS.hom_ext p fun u a => DS.map_inc p (𝟙 G) u a))
  map_comp {G G' G''} f g := NatTrans.ext (funext fun U => ModuleCat.hom_ext (DS.hom_ext p fun u a => by
    change DS.map p (f ≫ g) _ (inc p G u a) = DS.map p g _ (DS.map p f _ (inc p G u a))
    rw [DS.map_inc, DS.map_inc, DS.map_inc]
    rfl))
instance (R : Type) [CommRing R] : (phiPF p R).Additive where
  map_add {G G' f g} := NatTrans.ext (funext fun U => ModuleCat.hom_ext (DS.hom_ext p fun u a => by
    change DS.map p (f + g) _ (inc p G u a) = DS.map p f _ (inc p G u a) + DS.map p g _ (inc p G u a)
    rw [DS.map_inc, DS.map_inc, DS.map_inc, ← map_add]
    rfl))
def phi (R : Type) [CommRing R] : Shv R ⥤ Shv R := phiPF p R ⋙ presheafToSheaf _ _
instance (R : Type) [CommRing R] : (phi p R).Additive := by
  unfold phi
  infer_instance
def phiSec (G : Shv R) (U : Scheme.{0}) : DS p G U →ₗ[ULift.{1} R] Sec ((phi p R).obj G) U :=
  ((toSheafify Scheme.etaleTopology (phiP p G)).app (op U)).hom
theorem phiSec_res (G : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (x : DS p G U) :
    Sec.res g (phiSec p G U x) = phiSec p G V (DS.res p G g x) :=
  (congrArg (fun h => h.hom x) ((toSheafify Scheme.etaleTopology (phiP p G)).naturality g.op)).symm
def Sq.cmp {p : Z ⟶ S} (A : Sq p) : pullback p A.u ⟶ A.V :=
  A.pb.lift (pullback.fst p A.u) (pullback.snd p A.u) pullback.condition
@[reassoc (attr := simp)]
theorem Sq.cmp_v {p : Z ⟶ S} (A : Sq p) : A.cmp ≫ A.v = pullback.fst p A.u := A.pb.lift_fst _ _ _
@[reassoc (attr := simp)]
theorem Sq.cmp_r {p : Z ⟶ S} (A : Sq p) : A.cmp ≫ A.r = pullback.snd p A.u := A.pb.lift_snd _ _ _
def phiE (G : Shv R) : Fam0 p G ((phi p R).obj G) where
  app A := (phiSec p G A.U ∘ₗ inc p G A.u ∘ₗ (G.obj.map A.cmp.op).hom).toAddMonoidHom
  nat {A B} t a := by
    change Sec.res t.g (phiSec p G B.U (inc p G B.u (Sec.res B.cmp a))) =
      phiSec p G A.U (inc p G A.u (Sec.res A.cmp (Sec.res t.k a)))
    rw [phiSec_res, DS.res_inc p G t.g B.u A.u t.hu, res_res, res_res]
    congr 3
    exact B.pb.hom_ext (by simp [t.hv]) (by simp [t.hr])
end UpperTheory.Gal.TranscendenceTraces
end


