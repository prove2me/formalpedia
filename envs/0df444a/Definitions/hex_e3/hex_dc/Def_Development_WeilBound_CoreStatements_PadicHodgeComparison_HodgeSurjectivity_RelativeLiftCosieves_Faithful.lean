-- Prove2me | Definitions.hex_e3.hex_dc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_Faithful
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_Faithful
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:47:20.007272+00:00
-- url     : https://prove2.me/theorems/e3dc6210-9635-581e-ac28-d37409706201
-- title:
--   Faithful
-- statement:
--   Definitions and structural lemmas for Faithful, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/Faithful.lean

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto.EquivalenceOnIso
open Pb HT
variable {K : Type} [CommRing K] {W Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z}
def preim [Mono i] {T₁ T₂ : Thick (smFun W (i ≫ q))}
    (g : (smS (p := q) i rfl).G.obj T₁ ⟶ (smS (p := q) i rfl).G.obj T₂) : T₁ ⟶ T₂ :=
  mkH (γ := dividedPowersBot K) (p := 0) (q := i ≫ q) (κ := Ideal.Quotient.mk ⊥) g.φ (fun r => g.comm r) g.dp g.hle (by
    have e := g.pt
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : PtOver Z q (Ideal.Quotient.mk (⊥ : Ideal K)) (T₂.B ⧸ T₂.J) => z.1.1) e
    · apply (cancel_mono i).1
      exact (Category.assoc _ _ _).trans
        (congrArg (fun z : PtOver Z q (Ideal.Quotient.mk (⊥ : Ideal K)) (T₂.B ⧸ T₂.J) => z.1.2) e))
def lift (T : Thick (smFun Z q)) (w : Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ W)
    (hw : w ≫ i = pt (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T) :
    Thick (smFun W (i ≫ q)) :=
  mkT (γ := dividedPowersBot K) (p := 0) (q := i ≫ q) (κ := Ideal.Quotient.mk ⊥) T.B T.i T.J T.δ T.adm T.compat
    ⟨((show PtOver Z q (Ideal.Quotient.mk (⊥ : Ideal K)) (T.B ⧸ T.J) from T.y).1.1, w),
      (Category.assoc w i q).symm.trans ((congrArg (· ≫ q) hw).trans
        (show PtOver Z q (Ideal.Quotient.mk (⊥ : Ideal K)) (T.B ⧸ T.J) from T.y).2)⟩
    T.w
end CrystallineSemistableComparison.Onto.EquivalenceOnIso
namespace CrystallineSemistableComparison.Onto
end CrystallineSemistableComparison.Onto
end


