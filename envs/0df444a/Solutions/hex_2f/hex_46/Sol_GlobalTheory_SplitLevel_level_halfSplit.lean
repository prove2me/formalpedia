-- Prove2me | solution 1 for GlobalTheory.SplitLevel.level_halfSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T20:58:02.869979+00:00
-- url     : https://prove2.me/submissions/079a07f9-6c99-4437-922f-833fe2177899

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_9b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitsInLevelPrime
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_b7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelHalfSplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_eb.Thm_Formalism_L2_Pj_Mb_eq
import Theorems.hex_de.hex_b6.Thm_Formalism_L2_Pj_bar_core
import Theorems.hex_22.hex_4c.Thm_Formalism_L2_Pj_level_M
import Theorems.hex_02.hex_0e.Thm_Formalism_L2_Pj_piOf_mul_barE
import Theorems.hex_b7.hex_18.Thm_Formalism_L2_Pj_span_piOf
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_dd.hex_54.Thm_GlobalTheory_LevelSplit_splitsIn_level_prime
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SplitLevel
namespace GlobalTheory.SplitLevel
theorem _root_.solution : ∀ (D : D7) (T : Core D), LawsM T → ∀ (_ : ErrX D), ∃ π π' : 𝓞 D.host.E, HalfSplit T.Q.l (D.host.g 0) (D.host.g 1) π π' := by
  intro D T h EX
  have hp : ∀ i, piOf T EX i * T.Q.H.bar (piOf T EX i) = ((D.host.g i : ℕ) : 𝓞 D.host.E) := fun i => by
    rw [bar_core]; exact piOf_mul_barE T EX i
  have hM : T.Q.l.Mb = Ideal.span {piOf T EX 0 * piOf T EX 1} := by
    rw [← Ideal.span_singleton_mul_span_singleton, span_piOf T h, span_piOf T h, Mb_eq T h]
  exact ⟨piOf T EX 0, piOf T EX 1, D.host.g_prime 0, D.host.g_prime 1, D.host.g_ne,
    by rw [level_M T h, mul_comm], hp 0, hp 1, hM,
    GlobalTheory.LevelSplit.splitsIn_level_prime D 0, GlobalTheory.LevelSplit.splitsIn_level_prime D 1⟩
end GlobalTheory.SplitLevel
