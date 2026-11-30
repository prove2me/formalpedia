-- Prove2me | Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:45.163633+00:00
-- url     : https://prove2.me/theorems/19f076bc-ee72-5126-8239-854add667373
-- title:
--   Kummer H0 Surjection
-- statement:
--   Definitions and structural lemmas for Kummer H0 Surjection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
namespace LateralTheory.E.H2CurveOrder.KummerH0Surjection
def kumM (q : ℕ) : (kumSC q).X₃ ⟶ Gm := cokernel.desc (kernel.ι (powGm q)) (powGm q) (kernel.condition _)
instance kumM_mono (q : ℕ) : Mono (kumM q) :=
  inferInstanceAs (Mono (Abelian.factorThruCoimage (powGm q)))
def LeafKumSecSurj : Prop := ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) →
  Function.Surjective (Sec.map (kumM q) (U := U))
def LeafKumBij : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  Function.Bijective (HK.post ℤ ((chains ℤ).obj (sp B)) (kumM q) 0)
def unitsToSec (U : Scheme.{0}) : Additive (Γ(U, ⊤))ˣ →+ Sec Gm U where
  toFun x := ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op U)).hom ⟨x⟩
  map_zero' := by
    have := map_zero ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op U)).hom
    exact this
  map_add' x y := by
    have := map_add ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op U)).hom
      (⟨x⟩ : ULift (Additive (Γ(U, ⊤))ˣ)) ⟨y⟩
    exact this
def EtaleDegreeZeroCohomologyNaturallyIsoToSections : Prop := Hyps → ∃ e : ∀ (F : Shv ℤ) (X : Scheme.{0}), Sec F X ≃+ H ℤ (sch.obj X) F 0,
  ∀ {F G : Shv ℤ} (φ : F ⟶ G) (X : Scheme.{0}) (s : Sec F X),
    HK.post ℤ ((chains ℤ).obj (sch.obj X)) φ 0 (e F X s) = e G X (Sec.map φ s)
def LeafGmSecSurj : Prop := ∀ (B : Type) [CommRing B],
  Function.Surjective (unitsToSec (Spec (CommRingCat.of B)))
def EtaleUnitsDegreeZeroCohomologySurjectiveFromRingUnits : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B],
  ∃ u : Additive Bˣ →+ H ℤ (sp B) Gm 0, Function.Surjective u ∧
    ∀ x : Additive Bˣ, HK.post ℤ ((chains ℤ).obj (sp B)) (powGm q) 0 (u x) = u (q • x)
end LateralTheory.E.H2CurveOrder.KummerH0Surjection


