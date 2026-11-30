-- Prove2me | Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:53.984134+00:00
-- url     : https://prove2.me/theorems/90826e78-9b66-5736-b5a5-60b0ec118760
-- title:
--   Leaf Step Pf
-- statement:
--   Definitions and structural lemmas for Leaf Step Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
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
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
def LeafSep : Prop := ∀ (R : Type) [CommRing R] (G : Shv R) (X : Scheme.{0}) (W : X.Opens) (s : Sec G W.toScheme),
  (∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ rs h s = 0) → s = 0
def LeafSNloc : Prop := ∀ (R : Type) [CommRing R] (G : Shv R) (X : Scheme.{0}) (U W : X.Opens) (c : Sec G W.toScheme),
  (∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ Sec.res (V.ι ⁻¹ᵁ U).ι (rs h c) = 0) → Sec.res (W.ι ⁻¹ᵁ U).ι c = 0
def LeafSNext : Prop := ∀ (R : Type) [CommRing R] (G : Shv R) [Injective G] (X : Scheme.{0}) (U V W : X.Opens)
  (h : V ≤ W) (c : Sec G V.toScheme), Sec.res (V.ι ⁻¹ᵁ U).ι c = 0 →
  ∃ c' : Sec G W.toScheme, Sec.res (W.ι ⁻¹ᵁ U).ι c' = 0 ∧ rs h c' = c
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
def BdG (K : Cx R) {X : Scheme.{0}} (U : X.Opens) (n : ℤ) (W : X.Opens) : AddSubgroup (Sec (K.X n) W.toScheme) :=
  (((K.X (n - 1)).obj.map (W.ι ⁻¹ᵁ U).ι.op).hom.toAddMonoidHom.ker).map
    ((K.d (n - 1) n).hom.app (op W.toScheme)).hom.toAddMonoidHom
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf


