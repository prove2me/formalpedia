-- Prove2me | solution 1 for GlobalTheory.T.flag_compactification_adelic_unit_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:10.544407+00:00
-- url     : https://prove2.me/submissions/7906d6ac-1426-4143-9bc4-f6a3298460a3

import Mathlib
import Definitions.hex_b9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationAdelicUnitHeight
import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_b6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationAdelicUnitHeightStatement
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_01.hex_66.Thm_GlobalTheory_WholeDual_whole_inr_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
    {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : GlobalTheory.ShFam.FlagCpt Z e) {C : CxSt F} (hm : Mets Y C)
    (a : ℕ → Bool) (R : Option ℝ) (g : ℕ) (p : ℕ), p.Prime →
    (∀ (k : Fin g) x, UnitAt x (genAt (adlOf Y hm (wholeSym a R (Sum.inr k : Fin g ⊕ Fin g))).D x *
      genAt (adlOf Y hm (wholeSym a R (Sum.inl (Fin.rev k) : Fin g ⊕ Fin g))).D x)) ∧
    ∀ (k : Fin g) v, resP v = p → ∀ (ε : Ext v) (y : AlgPt Y.Y),
      (adlOf Y hm (wholeSym a R (Sum.inr k : Fin g ⊕ Fin g))).lg v ε y =
        -(adlOf Y hm (wholeSym a R (Sum.inl (Fin.rev k) : Fin g ⊕ Fin g))).lg v ε y +
        Real.log (ε.w (GlobalTheory.TrueGeo.valAt y.1 (genAt (adlOf Y hm (wholeSym a R (Sum.inr k : Fin g ⊕ Fin g))).D (below y.1) *
          genAt (adlOf Y hm (wholeSym a R (Sum.inl (Fin.rev k) : Fin g ⊕ Fin g))).D (below y.1)))) := by
  first | exact @GlobalTheory.WholeDual.whole_inr_dual | exact GlobalTheory.WholeDual.whole_inr_dual | (intros; apply GlobalTheory.WholeDual.whole_inr_dual <;> assumption)
end _root_.GlobalTheory.T
