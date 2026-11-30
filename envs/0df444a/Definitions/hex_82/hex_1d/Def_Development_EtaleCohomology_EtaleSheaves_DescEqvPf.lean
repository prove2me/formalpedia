-- Prove2me | Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf
-- name    : Development_EtaleCohomology_EtaleSheaves_DescEqvPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:28:41.148056+00:00
-- url     : https://prove2.me/theorems/821d2ba5-b438-59b9-9731-f5daf6d6208e
-- title:
--   Desc Eqv Pf
-- statement:
--   Definitions and structural lemmas for Desc Eqv Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescEqvPf.lean

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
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
namespace LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]
instance freeModPresE : PreservesColimitsOfShape (Discrete PEmpty.{1}) (ModuleCat.free.{1} (ULift.{1} R)) := by
  have := (ModuleCat.adj.{1} (ULift.{1} R)).leftAdjoint_preservesColimits
  infer_instance
instance freePresE : PreservesColimitsOfShape (Discrete PEmpty.{1}) (free R) := by unfold free freeP; infer_instance
end LateralTheory.E.DescEqvPf
namespace LateralTheory.E.DescEqvPf
variable {A R0 R1 : Type} [CommRing A] [CommRing R0] [CommRing R1] (e : A ≃+* R0 × R1)
def psi : Spec (.of R0) ⨿ Spec (.of R1) ⟶ Spec (.of A) :=
  coprodSpec R0 R1 ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
instance : IsIso (psi e) := by
  unfold psi
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (e.toCommRingCatIso).isIso_hom
  infer_instance
theorem inl_psi : coprod.inl ≫ psi e = Spec.map (CommRingCat.ofHom ((RingHom.fst R0 R1).comp e.toRingHom)) := by
  rw [psi, coprodSpec_inl_assoc, ← Spec.map_comp]; rfl
theorem inr_psi : coprod.inr ≫ psi e = Spec.map (CommRingCat.ofHom ((RingHom.snd R0 R1).comp e.toRingHom)) := by
  rw [psi, coprodSpec_inr_assoc, ← Spec.map_comp]; rfl
instance oi0 : IsOpenImmersion (Spec.map (CommRingCat.ofHom ((RingHom.fst R0 R1).comp e.toRingHom))) := by
  rw [← inl_psi]; infer_instance
instance oi1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom ((RingHom.snd R0 R1).comp e.toRingHom))) := by
  rw [← inr_psi]; infer_instance
end LateralTheory.E.DescEqvPf
namespace LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]
instance schPresPb : PreservesLimitsOfShape WalkingCospan sch := by unfold sch; infer_instance
variable {A R0 R1 : Type} [CommRing A] [CommRing R0] [CommRing R1] (e : A ≃+* R0 × R1)
end LateralTheory.E.DescEqvPf


