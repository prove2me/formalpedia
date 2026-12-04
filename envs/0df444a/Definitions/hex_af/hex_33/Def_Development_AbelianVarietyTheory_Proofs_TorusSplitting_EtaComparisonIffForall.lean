-- Prove2me | Definitions.hex_af.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaComparisonIffForall
-- name    : Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaComparisonIffForall
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:17:25.947375+00:00
-- url     : https://prove2.me/theorems/af33b673-7d7a-5086-8abf-5fa6d0ee8deb
-- title:
--   Eta Comparison Iff Forall
-- statement:
--   Definitions and structural lemmas for Eta Comparison Iff Forall, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/EtaComparisonIffForall.lean

import Mathlib
import Definitions.hex_2d.hex_cc.Def_Formalism_LocalToGlobal_ProjectiveLattices_I2AtFramePointsAlpha
import Definitions.hex_02.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_ArchimedeanEta_EtaleProductAlpha
import Definitions.hex_13.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_DifferentiableConjConj
import Definitions.hex_f0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SemicharUnitFrame
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_7e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EtaProductOfTorusBound
import Definitions.hex_b4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusConditionWithW0OfPins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EtaPinnedCompare
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj
  GlobalTheory.TorusFrameRigid GlobalTheory.EtaProdCompare
open ReciprocityTheory.ChartRestriction.G.I2 (TorusAt Vsp Hf PT)
open scoped ComplexConjugate
section Pins
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom}
def conjPer (W : UnfAt U k x) : Submodule ℂ ((W.F.Di (W.ik k)).La → ℂ) :=
  Submodule.span ℂ (Set.range fun (j : Fin W.g) a => star (W.Pm a j))
end Pins
section Bound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Z : FD.Data E r} {x : FD.Frame Z.Ψ r}
end Bound
section Record
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D}
def EtaComparisonAt (h : LawsP T) (tableLineDegreeTwo : ℝ) (j i : ℕ) (η : (recB h.toLawsCore).Cusp j (wEt D j i)) (DF m r1 Nc nt : ℕ)
    (R0 : ℝ) : Prop :=
  2 ≤ r1 → EtNum D.host.E D.R.r T.Q.l.M m r1 Nc nt tableLineDegreeTwo → EtParRun T j DF T.Q.l.M m R0 →
    IndefiniteRowSideFullHecke.EtaleProductIsoRefl.EtProdA h r1 Nc nt j i η →
    ∀ σ, GoodEmb T.Q.c σ → ∀ (k : (T.U j σ).Comp) (x : FD.Frame ((T.U j σ).X k).Ψ D.R.r),
      x ∈ ((T.U j σ).X k).dom →
      recNrm (T.U j σ) (xiR D) (wtA (wEt D j i)) (wEt D j i).n η.1 k x ≤
        Real.exp (-(i : ℝ) * (I2.phiFD ((T.U j σ).X k) (I2.th (E := D.host.E) T.Q.l.M R0) x - tableLineDegreeTwo))
end Record
end GlobalTheory.EtaPinnedCompare


