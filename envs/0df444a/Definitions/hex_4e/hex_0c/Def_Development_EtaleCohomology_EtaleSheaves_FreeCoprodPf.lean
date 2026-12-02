-- Prove2me | Definitions.hex_4e.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_FreeCoprodPf
-- name    : Development_EtaleCohomology_EtaleSheaves_FreeCoprodPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:12.215828+00:00
-- url     : https://prove2.me/theorems/4e0c5967-ef4e-5f61-8fbd-ee0170f3fe4b
-- title:
--   Free Coprod Pf
-- statement:
--   Definitions and structural lemmas for Free Coprod Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FreeCoprodPf.lean

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
namespace LateralTheory.E.FreeCoprodPf
variable {ι : Type} (X : ι → Scheme.{0})
def P0 : PSh where
  obj U := Σ j, (unop U ⟶ X j)
  map {U V} h := ↾fun (s : Σ j, (unop U ⟶ X j)) => (⟨s.1, h.unop ≫ s.2⟩ : Σ j, (unop V ⟶ X j))
  map_id U := by ext s <;> simp
  map_comp f g := by ext s <;> simp
def inj (j : ι) : yoneda.obj (X j) ⟶ P0 X where
  app U := ↾fun f => (⟨j, f⟩ : Σ j, (unop U ⟶ X j))
def isColimitCofanSigmaOfRepresentablePresheaves : IsColimit (Cofan.mk (P0 X) (inj X)) :=
  Cofan.IsColimit.mk _
    (fun s => { app := fun U => ↾fun (x : Σ j, (unop U ⟶ X j)) => (s.inj x.1).app U x.2
                naturality := fun U V h => by
                  ext x
                  exact NatTrans.naturality_apply (s.inj x.1) h x.2 })
    (fun s j => by ext U f; rfl)
    (fun s m hm => by
      ext U ⟨j, f⟩
      exact ConcreteCategory.congr_hom (congr_app (hm j) U) f)
def φ : P0 X ⟶ yoneda.obj (∐ X) where
  app U := ↾fun (x : Σ j, (unop U ⟶ X j)) => x.2 ≫ Sigma.ι X x.1
abbrev ψ := Functor.whiskerRight (φ X) uliftFunctor.{1}
instance : Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (ψ X) where
  imageSieve_mem {U} s := by
    let 𝒰 := (sigmaOpenCover X).pullback₁ s.down
    apply Scheme.etaleTopology.superset_covering _
      (Scheme.zariskiTopology_le_etaleTopology _ (Scheme.Cover.mem_grothendieckTopology 𝒰))
    refine (Sieve.generate_le_iff _ _).2 ?_
    rintro _ _ ⟨i⟩
    refine ⟨⟨⟨i, pullback.snd _ _⟩⟩, ?_⟩
    apply ULift.ext
    exact (pullback.condition (f := s.down) (g := (sigmaOpenCover X).f i)).symm
instance : Presheaf.IsLocallyInjective Scheme.etaleTopology.{0} (ψ X) where
  equalizerSieve_mem {U} x y h := by
    obtain ⟨⟨j, a⟩⟩ := x
    obtain ⟨⟨k, b⟩⟩ := y
    have h' : a ≫ Sigma.ι X j = b ≫ Sigma.ι X k := congrArg ULift.down h
    by_cases hjk : j = k
    · subst hjk
      obtain rfl := (cancel_mono (Sigma.ι X j)).1 h'
      refine Scheme.etaleTopology.superset_covering ?_ (Scheme.etaleTopology.top_mem _)
      intro V g _
      simp [Presheaf.equalizerSieve]
    · have := isEmpty_of_commSq_sigmaι_of_ne ⟨h'⟩ hjk
      exact Scheme.etaleTopology.superset_covering bot_le (Scheme.bot_mem_grothendieckTopology _)
variable (R : Type) [CommRing R]
instance : (ModuleCat.free (ULift.{1} R)).IsLeftAdjoint := ⟨_, ⟨ModuleCat.adj _⟩⟩
instance : PreservesColimitsOfShape (Discrete ι) (freeP R) := by
  unfold freeP; infer_instance
instance : PreservesColimitsOfShape (Discrete ι) (free R) := by
  unfold free; infer_instance
end LateralTheory.E.FreeCoprodPf


