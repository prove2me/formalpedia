-- Prove2me | solution 1 for GlobalTheory.LevRead.evR_pull_genScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:38.93931+00:00
-- url     : https://prove2.me/submissions/df04652a-7b6b-47a6-aedb-d589c977ab7c

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_b2.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExistsBorelOrthonormalMove
import Definitions.hex_79.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EqZeroOfMulEqZero
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
import Theorems.hex_09.hex_c5.Thm_GlobalTheory_LevRead_wchar_genScal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_d2.Thm_GlobalTheory_ThetaSumDescent_evR_frBor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevRead
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.LevRead
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] [Algebra c.F k] (d : DeltaDat Xo c 0) [Algebra d.c₂.F k]
    (hk : ∀ a : c.F, algebraMap d.c₂.F k (d.eF a) = algebraMap c.F k a) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c}
    (hf : f ∈ sec Xo c a n) {g : Rul d.Xo₂ d.c₂} (hP : Pull d f g) (t : kˣ) {y₀ y : FrPt Xo c k} {y₂ : FrPt d.Xo₂ d.c₂ k}
    (hb : FrBor (GlobalTheory.LevModel.genScal (Dw := Dw) t) y₀ y) (hov : FrOver d y₂ y) :
    evR d.Xo₂ d.c₂ g y₂ = (t : k) ^ n * evR Xo c f y₀ := by
  rw [hP k hk y₂ y hov, GlobalTheory.ThetaSumDescent.evR_frBor hf hb, wchar_genScal]
end GlobalTheory.LevRead
