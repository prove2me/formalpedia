-- Prove2me | Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
-- name    : Development_EtaleCohomology_KummerTheory_FlasquePf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:52.720139+00:00
-- url     : https://prove2.me/theorems/ac10962c-b2f6-576c-8867-4a3e2f4abd49
-- title:
--   Flasque Pf
-- statement:
--   Definitions and structural lemmas for Flasque Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.KummerTheory.FlasquePf
variable {R : Type} [CommRing R]
def toG (G : Shv R) {W : Scheme.{0}} (t : Sec G W) : (freeP R).obj (yoneda.obj W) ⟶ G.obj where
  app V := ModuleCat.freeDesc
    (TypeCat.ofHom fun (f : uliftFunctor.{1, 0}.obj ((yoneda.obj W).obj V)) => (Sec.res f.down t : G.obj.obj V))
  naturality V V' h := by
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc _ ((ModuleCat.free _).map (uliftFunctor.map ((yoneda.obj W).map h))
      (ModuleCat.freeMk x)) = (G.obj.map h).hom (ModuleCat.freeDesc _ (ModuleCat.freeMk x))
    rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    change (G.obj.map (h.unop ≫ x.down).op).hom t = (G.obj.map h).hom ((G.obj.map x.down.op).hom t)
    rw [op_comp, Functor.map_comp]
    rfl
def ofSec (G : Shv R) {W : Scheme.{0}} (t : Sec G W) : (free R).obj (yoneda.obj W) ⟶ G :=
  ((sheafificationAdjunction _ _).homEquiv _ G).symm (toG G t)
instance mono_freeP {W U : Scheme.{0}} (a : W ⟶ U) [Mono a] : Mono ((freeP R).map (yoneda.map a)) := by
  have : ∀ V, Mono (((freeP R).map (yoneda.map a)).app V) := by
    intro V
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective (Finsupp.mapDomain _)
    apply Finsupp.mapDomain_injective
    intro x y e
    apply ULift.ext
    exact (cancel_mono a).1 (congrArg ULift.down e)
  exact NatTrans.mono_of_mono_app _
instance mono_free {W U : Scheme.{0}} (a : W ⟶ U) [Mono a] : Mono ((free R).map (yoneda.map a)) := by
  change Mono ((presheafToSheaf _ _).map ((freeP R).map (yoneda.map a)))
  infer_instance
end LateralTheory.KummerTheory.FlasquePf


