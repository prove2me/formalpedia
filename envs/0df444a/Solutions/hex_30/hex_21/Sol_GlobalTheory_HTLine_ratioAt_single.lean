-- Prove2me | solution 1 for GlobalTheory.HTLine.ratioAt_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:46.618475+00:00
-- url     : https://prove2.me/submissions/f1ae68d0-8396-4f27-8a38-c45c9f748a59

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonal
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_fb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromPStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterSectionOnMapStatement
import Definitions.hex_66.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelWithRatio
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_HTLine_span_eq_single
import Theorems.hex_5a.hex_c8.Thm_GlobalTheory_HTLine_norm_eq_single
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.HTLine
theorem _root_.solution {Z : Mdl Y i₀} {st : ((E →+* ℂ) × ℕ) ⊕ ℕ} {U : Z.X.Opens} (hU : IsAffineOpen U) {m m' : ℕ}
    {A : Fin m → Γ(Z.X, U)} {B : Fin m' → Γ(Z.X, U)} (h : RatioAt Z st U A B) (k₁ : Fin m) (hk₁ : ∀ k, A k₁ ∣ A k)
    (k₂ : Fin m') (hk₂ : ∀ k, B k₂ ∣ B k) : RatioAt Z st U ![A k₁] ![B k₂] := by
  obtain ⟨hA, hB, hr⟩ := h
  refine ⟨span_eq_single A k₁ hk₁ ▸ hA, span_eq_single B k₂ hk₂ ▸ hB, fun y a φ hφ hy => ?_⟩
  rw [hr y a φ hφ hy, norm_eq_single y hU hy A k₁ hk₁, norm_eq_single y hU hy B k₂ hk₂]
end GlobalTheory.HTLine
