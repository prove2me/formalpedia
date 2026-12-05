-- Prove2me | solution 1 for Hlawka290.bridge_double_small_101_254_255_256_291_307
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:13:41.95376+00:00
-- url     : https://prove2.me/submissions/c403424b-865a-486f-b038-c84962515809

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module

set_option Elab.async false

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP31D10N64 : supportGrid310SharedP31D10N64.Valid (31/21:ℚ) (31/21:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay47_model : ClippedChartReplay 64 14 6 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 102526754145486959553265423962315604442899142223780246009232447591729258063963252229003873133811758066349444170934080057506699136055532770235671288016786352713014618383716232804362421255633452859343393390498428475038700913157037770719373843187906905627588064503616209173607349927507038585702884691828636782315498675655787056544156928256736738088810568366095718360 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay47_tree : ClippedChartTree 14 6 0 :=
  .split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1042518270837280600313883465531305995040131181639787219214274517900720577334694931101895196088126040030774418969948054049407318677073270227675969803434719492983605272388585942279773776094895198745951765526439067743269755940948314602623504700678274 (-177739519237863482499/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3032452724070497720958367223169602621207106499410314246939251434986809152987903846630177630680337808327815391825949021206704320398752241068745785612785494958910317547236077347978922008089276144145936893066509646651710256586178552866453967742914690 (-436584943907319139017/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3021291900491082787749588369636608548545659925306730032191146787553621281066912497780823346036453803105374598311957240654486045873166509973878764832299719778437152367577929473715325504097212912984367644238821949970122601554008764865232307115376770 (-111020539225105228419/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2977146831876829133344424276941661331168828245043752876349443598110843841618965637007858840077291521303640584155131301411547191059641897585159895520005875969648504087716950600613598005342623092541049630839177880062746966595454388209644070555721857 (-857245014190514427/250000000000000000:ℚ) true))

private theorem localReplay47_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay47_model.capPower j) (localReplay47_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay47_support_checked : ∀ j,((localReplay47_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay47_tree_checked : localReplay47_tree.check localReplay47_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall254CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay47_model.core.parameters p X localReplay47_model.core.orders localReplay47_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay47_model.core.signs i (localReplay47_model.core.orders i 0))
    (bank : ∀ j,(localReplay47_model.bank j).eval (chartPoint p X)≤(localReplay47_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay47_model.core.orders localReplay47_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay47_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay47_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay47_model,asRow,Row.eval]
    simp
  exact localReplay47_tree.sound ⟨hCore,localReplay47_cap_checked,bank⟩ ranges localReplay47_tree_checked

theorem exclude300DoubleSmall254CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay47_model.core.parameters.k:ℝ) (localReplay47_model.core.parameters.A:ℝ)
      (localReplay47_model.core.parameters.d:ℝ) X localReplay47_model.core.orders localReplay47_model.core.signs) : False := by
  have hA : (localReplay47_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay47_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay47_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay47_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay47_model.core.parameters.firstTail:ℝ)+(localReplay47_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay47_model.core.signs i (localReplay47_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall254CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay48_model : ClippedChartReplay 64 27 6 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 302335824007498341367074496759204568171054915497569144849287206981366143025939888952424800475195294558260405310152668969691424280078654367127781494175499259620127624827901758489391137585161996799248629773145086319124833380245867804523579291387099193246355512066245187777359735850666323761839169413342041101618609615582076155839355372755017614445900068046754791587602881272768375860077862304436960762437759799463994008682303558622339774148039962923533064385758930268095166191981591597727277323044719550300560482622665584327317442725004365663348817657050706477066358267159686644752411855018266627376756067774792199419519348102754255731632235633749114686031955567957436698792919258417097785305478176961 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay48_tree : ClippedChartTree 27 6 0 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 574524849977520197649302153831069656180526493253575108254448594266563083006947336104904752860290311798999954489220491532394807662946387394953702571620273069081459202894288656016922046741737649785059812409634697047388828135938665556613003825795202 (-444905959652593626447/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1567987345368396393866177538166086483361343203336318951905539166360464198197001311056334253936553625425852030494246531280726280886548046834097033495154453255153498781575780047280848203216162092924511977050473637382353645857143075006641824706535554 (-1778979807884411608629/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3019447413092450357358427561968538714245222522667373316493089303761509492520976727419766683874462845614941681027891569673870459432003132304704803559465287772553649636935646987696731882277648438435570391272750915108410786556946914551053372768518404 (-434712560398386051/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2411911490459351836782338264240351898209784214480133313440006850998760177872414116273969156021510591633476690821082968247268638054233272059409609379231314378473891349134934188860024740455988731797022553511956691025476210146199141101853318576349314 (-883559509064159467347/250000000000000000000:ℚ) true))

private theorem localReplay48_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay48_model.capPower j) (localReplay48_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay48_support_checked : ∀ j,((localReplay48_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay48_tree_checked : localReplay48_tree.check localReplay48_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall255CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay48_model.core.parameters p X localReplay48_model.core.orders localReplay48_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay48_model.core.signs i (localReplay48_model.core.orders i 0))
    (bank : ∀ j,(localReplay48_model.bank j).eval (chartPoint p X)≤(localReplay48_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay48_model.core.orders localReplay48_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay48_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay48_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay48_model,asRow,Row.eval]
    simp
  exact localReplay48_tree.sound ⟨hCore,localReplay48_cap_checked,bank⟩ ranges localReplay48_tree_checked

theorem exclude300DoubleSmall255CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay48_model.core.parameters.k:ℝ) (localReplay48_model.core.parameters.A:ℝ)
      (localReplay48_model.core.parameters.d:ℝ) X localReplay48_model.core.orders localReplay48_model.core.signs) : False := by
  have hA : (localReplay48_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay48_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay48_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay48_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay48_model.core.parameters.firstTail:ℝ)+(localReplay48_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay48_model.core.signs i (localReplay48_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall255CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay49_model : ClippedChartReplay 64 18 6 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 3554325903512708786878213293637716479668509745955454001429184415287359895714213951374237036342264849506337990075003407032889966229349650715951277541313227083673120332060913667199543325350928314447264526167842098874097912055917456775996283166655165277524343095110970717426522672822584944916631605864513781835701006989185643775196828947573442062977464046284083843694835162472869925101061327462142980409881980873077798194877797862807571201946122069188033787108085073173 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay49_tree : ClippedChartTree 18 6 0 :=
  .split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1410830215546420573360362300428004498747383870780957272921612856569833509870984133233264652012431898456585971469720999831872690586996603477456448986972463872530161816407711505620883747066359665616173301625851954583428692713581499727030900986409090 (-14203155491039856027/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3035411525240431049655918562649176546294134437287636876649215116267139268364020796109044027461822409663459050294815225724733569125679014468245720150674726152805545277300441011095198498315179338624947189111663864456879706686507537295800465101537408 (-218505467535750171/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2992441225325208134877268918474876842038167766593537852382037238589376878576652134290880311413613053041945188159033804520790652730244876946836561465266405856357523192351174673805554864100981749136816931649600010501462087728975205016931545593450624 (-13463264409112203/3906250000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2887882096616935525417680853028942975641536374764146833459924921039065293763421377560454193261254038934294161175023190416178109457240596604953997214790259588600477986176400755681583734904558995036387840617457997334485081264782670583550194670764293 (-415770985017054854439/125000000000000000000:ℚ) true))

private theorem localReplay49_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay49_model.capPower j) (localReplay49_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay49_support_checked : ∀ j,((localReplay49_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay49_tree_checked : localReplay49_tree.check localReplay49_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall256CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay49_model.core.parameters p X localReplay49_model.core.orders localReplay49_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay49_model.core.signs i (localReplay49_model.core.orders i 0))
    (bank : ∀ j,(localReplay49_model.bank j).eval (chartPoint p X)≤(localReplay49_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay49_model.core.orders localReplay49_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay49_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay49_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay49_model,asRow,Row.eval]
    simp
  exact localReplay49_tree.sound ⟨hCore,localReplay49_cap_checked,bank⟩ ranges localReplay49_tree_checked

theorem exclude300DoubleSmall256CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay49_model.core.parameters.k:ℝ) (localReplay49_model.core.parameters.A:ℝ)
      (localReplay49_model.core.parameters.d:ℝ) X localReplay49_model.core.orders localReplay49_model.core.signs) : False := by
  have hA : (localReplay49_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay49_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay49_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay49_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay49_model.core.parameters.firstTail:ℝ)+(localReplay49_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay49_model.core.signs i (localReplay49_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall256CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay50_model : ClippedChartReplay 64 13 4 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 96345553072086503066095813372402666220285363624027462840388833486354630219662687805559364211855523215828710648707013091955171079317901858813474241066930108648509629403437662635954597784637255752454684469087013873795240324100574221246517677035583197044634004176206614339159186548241385029231619763809488819368314233999699220315358539857 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay50_tree : ClippedChartTree 13 4 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2730205356560890417996536583612303171712608812383058767670764907782234134695104095534149920016085286361241721769837130672898316118041582859525484096435284738160029562447285231160336105541284981820496202202152547326238579901540370532717312972030208 (-786140261542797669/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2674370867941828063777247289492501186661295488384526119079143165242849392087620987678553508660246123906079741742105681761295549602685975969524392010116424663244390285108014669118725101745797260244873300318964472792732401806556112680584381146960001 (-770063165032909664451/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1518044307970096789703401289954560597279562880716862728087125962553327497830920057795596220504609682689351812384519028572597570679037655893136652135530173268308161155532702234698899024676915845416541196894546899361516701172594093838476355573862658 (-1757796524589296088441/500000000000000000000:ℚ) true)))

private theorem localReplay50_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay50_model.capPower j) (localReplay50_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay50_support_checked : ∀ j,((localReplay50_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay50_tree_checked : localReplay50_tree.check localReplay50_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall291CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay50_model.core.parameters p X localReplay50_model.core.orders localReplay50_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay50_model.core.signs i (localReplay50_model.core.orders i 0))
    (bank : ∀ j,(localReplay50_model.bank j).eval (chartPoint p X)≤(localReplay50_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay50_model.core.orders localReplay50_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay50_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay50_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay50_model,asRow,Row.eval]
    simp
  exact localReplay50_tree.sound ⟨hCore,localReplay50_cap_checked,bank⟩ ranges localReplay50_tree_checked

theorem exclude300DoubleSmall291CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay50_model.core.parameters.k:ℝ) (localReplay50_model.core.parameters.A:ℝ)
      (localReplay50_model.core.parameters.d:ℝ) X localReplay50_model.core.orders localReplay50_model.core.signs) : False := by
  have hA : (localReplay50_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay50_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay50_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay50_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay50_model.core.parameters.firstTail:ℝ)+(localReplay50_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay50_model.core.signs i (localReplay50_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall291CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay51_model : ClippedChartReplay 64 17 6 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 39411739694590812017334596685747810921859128037457333659563082352419270423008886445129589172504768401076440821155542273334825755143265203511591599503354083616205925519213328117184745885415630388326689570460213857497846750905880338898318602562460556388386424383096887513913526914635652896285836522993793199392453531294773588727205569324120770997780045740130085000604901093912209155681657310225602540238920906126820922494521149861741197181013 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay51_tree : ClippedChartTree 17 6 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2664485901202122520906701201734561126927440809187800513255768637667811789756562221736690152814017673554695763446405932922775465048482002125173315949225885506817010732466240426392310991013325035295301916695607990854455106041876174660904898421063809 (-66496166837558089533/20000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2772292978065561534720929274638413679498992756663549017413832802095607835533920889891348347577049691968100373683071069930840237889262989627267568831857274737634105290763986040973590049124231902465726843117062510329409293272323744995927874846019713 (-159651806917939886349/50000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1501317359342835464196505740278053966134987772868333286046087197120911563543388642352165042289899924514552894487805868036736464920741237371564783828959873460448596677863709211647556304779527472876172166074793308712227349659844258005198140679942402 (-17693981924653488771/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1028885463235394977140453194307160800908184063001853246405124746677607916517485294168004100396155817461239226446900485604453520895302560146443676567538816427100936801581858124226702520087609160565181875963263269127754352665125186054408239449534722 (-1769568927192691272651/500000000000000000000:ℚ) true))))

private theorem localReplay51_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay51_model.capPower j) (localReplay51_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay51_support_checked : ∀ j,((localReplay51_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay51_tree_checked : localReplay51_tree.check localReplay51_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall307CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay51_model.core.parameters p X localReplay51_model.core.orders localReplay51_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay51_model.core.signs i (localReplay51_model.core.orders i 0))
    (bank : ∀ j,(localReplay51_model.bank j).eval (chartPoint p X)≤(localReplay51_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay51_model.core.orders localReplay51_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay51_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay51_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay51_model,asRow,Row.eval]
    simp
  exact localReplay51_tree.sound ⟨hCore,localReplay51_cap_checked,bank⟩ ranges localReplay51_tree_checked

theorem exclude300DoubleSmall307CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay51_model.core.parameters.k:ℝ) (localReplay51_model.core.parameters.A:ℝ)
      (localReplay51_model.core.parameters.d:ℝ) X localReplay51_model.core.orders localReplay51_model.core.signs) : False := by
  have hA : (localReplay51_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay51_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay51_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay51_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay51_model.core.parameters.firstTail:ℝ)+(localReplay51_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay51_model.core.signs i (localReplay51_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall307CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay52_model : ClippedChartReplay 64 25 6 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 1966479554520009904074668771196881258323338884280783621425103701679531162584083487399935223203161823257463883980567618191094261186593144261295251905820489926648107232650637593559115011399131197557986611348958640028898978686057726789626635189656659287126912492873609330669043362666836339795422684509383368875677289329806131949879625661473516938502424875676736828118537827580219856248343949859818498379126036848270755264467130166849302268446775048807771047721597764771252039408371260292037200022356983775449311568889412463936390935196444993645585543471351697665479588648460188545496266300477716383795132838887044052633229183349632710686122078694564 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay52_tree : ClippedChartTree 25 6 0 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 624575044451510876876930330619343010735769370983857731023807887424261221263258256068919028574007991758865359246518769273179408720638903887777644472951541447863351583111157947159184360053580164695176920387010192849259438847244320674299323305820416 (-11120264582196205803/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2722091372779467752608490819000948304130669710288577075507515559212040422919081124428456247278962696131064147639351465207359681547946876354301167268969640669468493318052831856969043771444919578222180815880750207249262219437658121622136122605285506 (-1761195666310786259583/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2991930262672357541133852964059892754577394900285015606647567469670762157392425973689651989994350081980445180003606193764300128804941072919488989130982236662897637749631498807198899450057676918317014045332652247515817810466823939448502407769481346 (-8815484376851529111/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3001555307083837241549458884046502023287548146810068493691993422513139331410031129619626860445118587583009499857421425346073404807122528027438274398416891930937948994465578791358435265735417388632436484626008275889999706163375000739191697783599234 (-864273219027341979/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2926303195779189037613377428067998751177303738169585380390488781754882700600363832115461092266302778961029641771833837356186783691176183532663752758042902345903368354967648745630806136415915027703798466764758501697419427694578636394611642361360513 (-421302506039609607/125000000000000000:ℚ) true))

private theorem localReplay52_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay52_model.capPower j) (localReplay52_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay52_support_checked : ∀ j,((localReplay52_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay52_tree_checked : localReplay52_tree.check localReplay52_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall101CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay52_model.core.parameters p X localReplay52_model.core.orders localReplay52_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay52_model.core.signs i (localReplay52_model.core.orders i 0))
    (bank : ∀ j,(localReplay52_model.bank j).eval (chartPoint p X)≤(localReplay52_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay52_model.core.orders localReplay52_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay52_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay52_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay52_model,asRow,Row.eval]
    simp
  exact localReplay52_tree.sound ⟨hCore,localReplay52_cap_checked,bank⟩ ranges localReplay52_tree_checked

theorem exclude300DoubleSmall101CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay52_model.core.parameters.k:ℝ) (localReplay52_model.core.parameters.A:ℝ)
      (localReplay52_model.core.parameters.d:ℝ) X localReplay52_model.core.orders localReplay52_model.core.signs) : False := by
  have hA : (localReplay52_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay52_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay52_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay52_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay52_model.core.parameters.firstTail:ℝ)+(localReplay52_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay52_model.core.signs i (localReplay52_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall101CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

private theorem bridgeWideChart {p : ℝ} (ha : 3 ≤ p) {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) X orders signs) :
    OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) X orders signs := by
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) ha
  have k : (27331/25000:ℝ) ≤ lower300K p := by
    unfold lower300K
    linarith only [inv]
  have cap : 3*lower300Q p ≤ (2525301/1000000:ℝ) := by
    unfold lower300Q
    linarith only [inv]
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k (by linarith only [ha]) chart.raw k) cap,
    chart.permutation,chart.main,chart.ordered⟩

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 6) :
    Lower300Adverse p ((![101,254,255,256,291,307] : Fin 6 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (101 : Fin 409)).1 (representativePattern (101 : Fin 409)).2 at fixed
    have pattern : representativePattern (101 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![true,false,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall101CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (254 : Fin 409)).1 (representativePattern (254 : Fin 409)).2 at fixed
    have pattern : representativePattern (254 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![true,false,false],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall254CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,false]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (255 : Fin 409)).1 (representativePattern (255 : Fin 409)).2 at fixed
    have pattern : representativePattern (255 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![true,false,false],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall255CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (256 : Fin 409)).1 (representativePattern (256 : Fin 409)).2 at fixed
    have pattern : representativePattern (256 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![true,false,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall256CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (291 : Fin 409)).1 (representativePattern (291 : Fin 409)).2 at fixed
    have pattern : representativePattern (291 : Fin 409) = (![![0,1,2],![0,2,1],![2,0,1]], ![![true,true,true],![false,true,false],![true,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall291CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,true]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (307 : Fin 409)).1 (representativePattern (307 : Fin 409)).2 at fixed
    have pattern : representativePattern (307 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![true,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall307CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed

#print axioms solution
