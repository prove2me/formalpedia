-- Prove2me | Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:45.61847+00:00
-- url     : https://prove2.me/theorems/635ea32e-eefa-52c0-bacc-244badefe937
-- title:
--   Conj Cm Host Root Ne Self
-- statement:
--   Definitions and structural lemmas for Conj Cm Host Root Ne Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConjCmHostRootNeSelf.lean

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d7.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LongGeneratorWeights
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormGeneratorIffPrincipal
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
namespace GlobalTheory.LeafCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.LongGeneratorWeights
variable {D : D7}
def NoBaseRows (T : Top D) : Prop :=
  ∀ (large₂ : SizeData₂ D) (j : ℕ), InR D j → ∀ w : WeightFamilies.Wt D j, ThetaWt D w →
    SupBoundPageRows D large₂ w → 2 ≤ large₂.sc.L → WeightAlgebra.DF w + 2 ≤ qq D → T.Q.l.Mb.IsPrincipal →
    ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∀ k : (T.U j σ).Comp,
      ∃ f ∈ T.C j w,
        (∃ (x : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F),
          (P ∈ harmA (Dw := T.Q.Dw j) T.Q.c (wtA w) w.n ∧
            ∀ σ' : T.Q.c.F →+* ℂ, l1At σ' P ≤ Real.exp (140 * D.R.r * large₂.sc.L * WeightAlgebra.DF w)) ∧
          IsThRule (T.Q.Xo j) T.Q.c (T.nab j) x P f) ∧ NeZeroOn T j σ k f
def WeightsExist : Prop :=
  ∀ (D : D7) (T : Top D) (h : LawsP T) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CR CT : ℝ) (j : ℕ) (hj : InR D j)
    (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ),
    Formalism.MainNotions.Gaps.FamilyHypotheses.HypPage large₂ (recPJ h j hj) H C2 A2 CR CT ka wL wF Tn nP nW h0 →
    (∃ w2 : WeightFamilies.Wt D j, IsG2 wL wF w2) ∧ (j < D.R.m → ∃ w1 : WeightFamilies.Wt D j, IsDoubledWeightWithShift wL w1 nW)
end GlobalTheory.LeafCompare


