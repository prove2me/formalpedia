-- Prove2me | Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:25:51.224143+00:00
-- url     : https://prove2.me/theorems/165d901e-ee4b-5a5e-9fbf-0c2c73afc9cc
-- title:
--   Leaf Kum Seq Pf
-- statement:
--   Definitions and structural lemmas for Leaf Kum Seq Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSeqPf.lean

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
namespace LateralTheory.E.H2CurveOrder.LeafKumSeqPf
def powNat (q : ℕ) : unitsF ⟶ unitsF where
  app A := ModuleCat.ofHom
    { toFun := fun g => ⟨q • g.down⟩
      map_add' := fun x y => congrArg ULift.up (smul_add q x.down y.down)
      map_smul' := fun c x => congrArg ULift.up (smul_comm q c.down x.down) }
  naturality A B f := by
    ext x
    exact congrArg ULift.up (map_nsmul _ q x.down).symm
def powGm (q : ℕ) : Gm ⟶ Gm := (presheafToSheaf _ _).map (Functor.whiskerLeft Scheme.Γ (powNat q))
def kumSC (q : ℕ) : ShortComplex (Shv ℤ) :=
  ShortComplex.mk (kernel.ι (powGm q)) (cokernel.π (kernel.ι (powGm q))) (cokernel.condition _)
def LeafKumMu : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  Nonempty (H ℤ (sp B) (kernel (powGm q)) 1 ≃+ Ht q (sp B) 1 1)
def KummerUnitsSurjectH0 : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) →
  ∃ c : Additive Bˣ →+ H ℤ (sp B) (kumSC q).X₃ 0, Function.Surjective c ∧
    ∀ u : Additive Bˣ, c (q • u) ∈ (HK.post ℤ ((chains ℤ).obj (sp B)) (kumSC q).g 0).range
end LateralTheory.E.H2CurveOrder.LeafKumSeqPf


