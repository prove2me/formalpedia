-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.GenId.IsQuot.mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:55.647677+00:00
-- url     : https://prove2.me/submissions/f976154d-951d-4d9b-a884-c99ac1fda12c

import Mathlib
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_55.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedImmersionBaseChange
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValues
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvd
import Definitions.hex_7d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointOfIntegralPoint
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Theorems.hex_a1.hex_a6.Thm_GlobalTheory_ShFam_Pad_GenId_valF_one
import Theorems.hex_ef.hex_52.Thm_GlobalTheory_ShFam_Pad_GenId_ext_chart
import Theorems.hex_41.hex_a0.Thm_GlobalTheory_ShFam_Pad_GenId_val_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_20.Thm_GlobalTheory_FieldPtGlue_valF_restrict
import Theorems.hex_aa.hex_48.Thm_GlobalTheory_GeneratorFunctor_Pt_ext_chart
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_MatchCoord_valF_mul
import Theorems.hex_ae.hex_74.Thm_GlobalTheory_ShFam_Pad_Pull_valF_mul
import Theorems.hex_3f.hex_28.Thm_GlobalTheory_ZH_Regular_val_ne_zero
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_ZH_TorsFrame_valF_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Pad.GenId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) {Z : LocM.Mdl Y i₀}
include hp hW
variable {b b' : Bool} {st st' : ((E →+* ℂ) × ℕ) ⊕ ℕ} {x : Letter Dw}
variable (hty : ∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) {M : LineModel Z b st x} {M' : LineModel Z b' st' x}
namespace GlobalTheory.ShFam.Pad.GenId
namespace IsQuot
theorem _root_.solution {i : Fin M.L.n} {j : Fin M'.L.n} {V V' : Z.X.Opens} {s : Γ(Z.X, V)} {s' : Γ(Z.X, V')}
    (h : IsQuot M M' i j 1 s) (h' : IsQuot M' M j i 1 s') (hi : V ≤ M.L.U i) {k : Type} [Field k] {w : Sp k ⟶ Z.X}
    (hw : ⊤ ≤ w ⁻¹ᵁ V) (hw' : ⊤ ≤ w ⁻¹ᵁ V') : valF w V s * valF w V' s' = 1 := by
  have e : resG Z.X (inf_le_left : V ⊓ V' ≤ V) s * resG Z.X (inf_le_right : V ⊓ V' ≤ V') s' = 1 := by
    refine ext_chart hp hW fun k _ w a ha hw => ?_
    have e₁ := h k w a ha fun q hq => (hw hq).1
    have e₂ := h' k w a ha fun q hq => (hw hq).2
    rw [valF_mul hw, valF_restrict _ hw, valF_restrict _ hw, valF_one hw]
    refine mul_right_cancel₀ (val_ne_zero M ha fun q hq => hi (hw hq).1) ?_
    rw [Nat.cast_one, one_mul] at e₁ e₂
    rw [mul_right_comm, e₁, mul_comm, e₂, one_mul]
  have hw₂ : ⊤ ≤ w ⁻¹ᵁ (V ⊓ V') := fun q hq => ⟨hw hq, hw' hq⟩
  have := congrArg (valF w _) e
  rwa [valF_mul hw₂, valF_restrict _ hw₂, valF_restrict _ hw₂, valF_one hw₂] at this
end IsQuot
end GlobalTheory.ShFam.Pad.GenId
