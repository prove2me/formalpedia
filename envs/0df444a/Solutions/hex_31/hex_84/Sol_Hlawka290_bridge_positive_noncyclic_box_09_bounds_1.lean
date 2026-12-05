-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_09_bounds_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:44:54.551479+00:00
-- url     : https://prove2.me/submissions/e3145204-7c90-479a-bd66-1fe2233dd45b

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP31D10N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231510525340, 10231510525343), (10464723377669, 10464723377672), (10699624996547, 10699624996550),
  (10936202131085, 10936202131088), (11174441828408, 11174441828411), (11414331422720, 11414331422723), (11655858524911, 11655858524914),
  (11899011012692, 11899011012695), (12143777021208, 12143777021211), (12390144934106, 12390144934109), (12638103375033, 12638103375036),
  (12887641199534, 12887641199537), (13138747487323, 13138747487326), (13391411534912, 13391411534915), (13645622848579, 13645622848582),
  (13901371137638, 13901371137641), (14158646308019, 14158646308022), (14417438456121, 14417438456124), (14677737862932, 14677737862935),
  (14939534988402, 14939534988405), (15202820466046, 15202820466049), (15467585097778, 15467585097781), (15733819848954, 15733819848957),
  (16001515843620, 16001515843623), (16270664359942, 16270664359945), (16541256825830, 16541256825833), (16813284814723, 16813284814726),
  (17086740041543, 17086740041546), (17361614358805, 17361614358808), (17637899752871, 17637899752874), (17915588340346, 17915588340349),
  (18194672364614, 18194672364617), (18475144192491, 18475144192494), (18756996311007, 18756996311010), (19040221324303, 19040221324306),
  (19324811950639, 19324811950642), (19610761019503, 19610761019506), (19898061468831, 19898061468834), (20186706342310, 20186706342313),
  (20476688786787, 20476688786790), (20768002049754, 20768002049757), (21060639476928, 21060639476931), (21354594509904, 21354594509907),
  (21649860683890, 21649860683893), (21946431625513, 21946431625516), (22244301050699, 22244301050702), (22543462762617, 22543462762620),
  (22843910649694, 22843910649697), (23145638683689, 23145638683692), (23448640917826, 23448640917829), (23752911484986, 23752911484989),
  (24058444595961, 24058444595964), (24365234537748, 24365234537751), (24673275671905, 24673275671908), (24982562432953, 24982562432956),
  (25293089326826, 25293089326829), (25604850929365, 25604850929368), (25917841884857, 25917841884860), (26232056904614, 26232056904617),
  (26547490765602, 26547490765605), (26864138309093, 26864138309096), (27181994439370, 27181994439373), (27501054122463, 27501054122466),
  (27821312384915, 27821312384918)
]

def supportGrid310SharedP31D10N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP31D10N64[i.val]!⟩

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

private def p463_supportWords : Array ℕ := #[409380448402903271576118061998216434895552714880922206176471476182608418290328895839531578866684502053718645633794578176068642316049429753299202025604306666282887720208722085195943765854229731176012828648832345218828581708283115456832390020503150255253851766582072140705494175076203751085817421201622703302156725657251252974209289108404434449919940569749330613157791347405883459289315422059646486849053546752499345,
  984405050795476212734877906511850755328879711949847701053423924163269493205830442378337927074717954839471445107768758617976504555090808932962136166216899864621299011646637180957844439520849412183764280697515393606247942674213906327019382069605994231867245767356027892341113621893795939933963544844158227122936452277170483456190015029357042564239749677931425887174200647966321591237556660430443746699929757933908521,
  887597673534449229607939363893361609254063854581233275111670371254467024643857167894408508993065798720243159345620964497982162077417875845379151549230548792224584218442402169938201435967564753870111332654374939766854662231083498437395270728169055634814852213424752566822129887295160527047188849220113842856817382953464224796798602324730926198803116193323818831683807592475052870227156416060688692588649570453113915,
  963757646934460296563240805211308280390000462068922747988468661894251007853032667826964367059129839028131785256713954665544443836676235215439547271094199487608379816872207294108880464791721862887703995245263288329932309604093367101363250127176835227167885403376189968207121127722351554057023018995079255865006819288612890645117412068141951772847790727770094723455386463929357115196467547630083762544459433982644756,
  960565368351121323422414216348721071711746022959446223139550927449774634959488951494411915706244716310871821652084516079892594242636980903151864137714644766613409692868304666137747539621421004885806469506739673870208865916021999454754331923963368970938200834534789511052868096992380762143520245946534645918014354038542176124647500648966513306407329227593935268623565197381431209266058292188426423350653261102775907,
  421720697794160037473135700754746521013847859607464760841369271748143059095180054511443281345128805648161298128251184944853003587740149519763402054342217231300021272224418290769203522623693692871466963105333571094574003188584735211799173614202358849393940399549616266196828814905170850787771280363611108567923400400567744986019204415871584282844724255610561650877766314591876220791736688267020095324857640187000886,
  41294230906348693981985183]

private def p463_model : ClippedChartReplay 64 97 10 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p463_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1993226963593/2000000000000:ℚ),(39146820131/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p463_tree : ScopedClippedTree 97 10 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251560578750095454618166903305499261006961144177198117845111045092857941459033052619934582807777113091763553253189463416505122211353432912297866091983559071368019755731988406933704657530157594883781794554814431538473151544534951399214679488856320 (-457158306936166917/122070312500000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251359314111334359169527860762262763686002777933937017251361665062508221242711668853511433277835973437440163832427887782487758726906203589133003525158670859239230841737375067405952002148378301321168075273181969619602562886103790739057529303101698 (-117025281059030639287/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251564251367420434165533114075241069800701752379028096921987591605164656324653853212634099656460304897488995448739487152202136427850905088792203655149352977972016677346472960170826077693184196146042715326466537192081231029953697775421366548955392 (-187252247078062233/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250716423751052094642005929514698224864401868908888248182337816993154720403125452322088282562362589437198308180114220133683346843211585530191985772016490181873251385287110367232453511895410140135764680874195937057850525182244619043126248443474050 (-93601711771112587/25000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249209556676946387832789715283808698579967621891881481340025333026015035706676468443679901538630633227691683037630350463611277497482184512769476827349649077106608172459336964819642682121098651759207633115397455827712380053379438205101066090123394 (-5847395336289519/1562500000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250085254509889487185238271891082667633412591054417543400993700047350642922020126083301097626538236059252467530217799424132626279482357279608980080448611631803989990481790489706278197873228038586302072589152548723362231762455370039805235048763522 (-2339588428930139/625000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249827155466860692560121027943450191677187948185029906464983020121920712662300585570643591410629256179582556728953319449798224046651033401723823010052921374576578911037380316961414588791258722930701639950945582675796170963212072149031190776119558 (-187152214911874269/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250160009202945646451452916653007386282166173536892885163960602367495272029629005312369011802823404617574798457279602984851537085400527625001747241734506044475377320471951830570248090541370318558301908720515403366478607934319749418731922610848007 (-4679284460387007/1250000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251503275501063209386805674549508117321693452046008945004621502501217425711348547668406638603669155300007651796400251901042734546392245309403778335932025823330431068202857111971767465592439779625269154736213930858190164045145030737949877978398984 (-93624372188295807/25000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251640881439535250529460507083427377593848625266659490373893253226270302269447795719790316638073237171143852395816911644864277237323966857652632706840875433243962327804935252524217507483460651663568463299586839764387200873997587982896675955900674 (-234070825397261596851/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248909235558153393961930798191030683757405967613593225350442762133553428418324089669906164611923225889170394636383375217368883838105894788816528354258552197510074691243441668675039301877226012242595313683521322096080405902873298659012436938064132 (-93549674510647017/25000000000000000:ℚ) true))))

private theorem p463_cap_checked : ∀ j,ClippedCapPowers.Valid (p463_model.capPower j) (p463_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def p463_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤97) (j : Fin n) :
    Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p463_supportThrough32 : ∀ j : Fin 32,((p463_model.core.support (p463_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p463_model.core.support (p463_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p463_supportThrough64 : ∀ j : Fin 32,((p463_model.core.support (p463_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p463_model.core.support (p463_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p463_supportThrough96 : ∀ j : Fin 32,((p463_model.core.support (p463_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p463_model.core.support (p463_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p463_supportThrough97 : ∀ j : Fin 1,((p463_model.core.support (p463_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 1,((p463_model.core.support (p463_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p463_support_checked : ∀ j,((p463_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p463_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p463_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p463_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p463_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p463_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p463_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h97 : j.val<97
  · let offset : Fin 1 := ⟨j.val-96,by omega⟩
    have atIndex : p463_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p463_supportThrough97 offset
    rwa [atIndex] at valid
  omega

private def p463_packedTree0 : ScopedClippedTree 97 10 :=
  .split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251560578750095454618166903305499261006961144177198117845111045092857941459033052619934582807777113091763553253189463416505122211353432912297866091983559071368019755731988406933704657530157594883781794554814431538473151544534951399214679488856320 (-457158306936166917/122070312500000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251359314111334359169527860762262763686002777933937017251361665062508221242711668853511433277835973437440163832427887782487758726906203589133003525158670859239230841737375067405952002148378301321168075273181969619602562886103790739057529303101698 (-117025281059030639287/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251564251367420434165533114075241069800701752379028096921987591605164656324653853212634099656460304897488995448739487152202136427850905088792203655149352977972016677346472960170826077693184196146042715326466537192081231029953697775421366548955392 (-187252247078062233/50000000000000000:ℚ) true)))

private theorem p463_packedTree0OK : p463_packedTree0.check p463_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p463_packedTree1 : ScopedClippedTree 97 10 :=
  .split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250716423751052094642005929514698224864401868908888248182337816993154720403125452322088282562362589437198308180114220133683346843211585530191985772016490181873251385287110367232453511895410140135764680874195937057850525182244619043126248443474050 (-93601711771112587/25000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249209556676946387832789715283808698579967621891881481340025333026015035706676468443679901538630633227691683037630350463611277497482184512769476827349649077106608172459336964819642682121098651759207633115397455827712380053379438205101066090123394 (-5847395336289519/1562500000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250085254509889487185238271891082667633412591054417543400993700047350642922020126083301097626538236059252467530217799424132626279482357279608980080448611631803989990481790489706278197873228038586302072589152548723362231762455370039805235048763522 (-2339588428930139/625000000000000:ℚ) true)))

private theorem p463_packedTree1OK : p463_packedTree1.check p463_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p463_packedTree2 : ScopedClippedTree 97 10 :=
  .split 0 true p463_packedTree0 p463_packedTree1

private theorem p463_packedTree2OK : p463_packedTree2.check p463_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p463_packedTree0OK,p463_packedTree1OK⟩

private def p463_packedTree3 : ScopedClippedTree 97 10 :=
  .split 0 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249827155466860692560121027943450191677187948185029906464983020121920712662300585570643591410629256179582556728953319449798224046651033401723823010052921374576578911037380316961414588791258722930701639950945582675796170963212072149031190776119558 (-187152214911874269/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250160009202945646451452916653007386282166173536892885163960602367495272029629005312369011802823404617574798457279602984851537085400527625001747241734506044475377320471951830570248090541370318558301908720515403366478607934319749418731922610848007 (-4679284460387007/1250000000000000:ℚ) true))

private theorem p463_packedTree3OK : p463_packedTree3.check p463_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p463_packedTree4 : ScopedClippedTree 97 10 :=
  .split 1 true p463_packedTree2 p463_packedTree3

private theorem p463_packedTree4OK : p463_packedTree4.check p463_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p463_packedTree2OK,p463_packedTree3OK⟩

private def p463_packedTree5 : ScopedClippedTree 97 10 :=
  .split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251503275501063209386805674549508117321693452046008945004621502501217425711348547668406638603669155300007651796400251901042734546392245309403778335932025823330431068202857111971767465592439779625269154736213930858190164045145030737949877978398984 (-93624372188295807/25000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251640881439535250529460507083427377593848625266659490373893253226270302269447795719790316638073237171143852395816911644864277237323966857652632706840875433243962327804935252524217507483460651663568463299586839764387200873997587982896675955900674 (-234070825397261596851/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248909235558153393961930798191030683757405967613593225350442762133553428418324089669906164611923225889170394636383375217368883838105894788816528354258552197510074691243441668675039301877226012242595313683521322096080405902873298659012436938064132 (-93549674510647017/25000000000000000:ℚ) true)))

private theorem p463_packedTree5OK : p463_packedTree5.check p463_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p463_packedTree6 : ScopedClippedTree 97 10 :=
  .split 2 true p463_packedTree4 p463_packedTree5

private theorem p463_packedTree6OK : p463_packedTree6.check p463_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p463_packedTree4OK,p463_packedTree5OK⟩

private theorem p463_tree_checked : p463_tree.check p463_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p463_tree=p463_packedTree6 from rfl]
  exact p463_packedTree6OK

private theorem p463_numeric300PositiveNoncyclic309d100To31d10Diag0MaxTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p463_model.core.parameters p X p463_model.core.orders p463_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p463_model.core.signs i (p463_model.core.orders i 0))
    (bank : p463_tree.BanksSound p463_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p463_model.core.orders p463_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p463_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p463_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p463_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p463_cap_checked,fun j => Fin.elim0 j⟩ ranges p463_tree bank p463_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Diag0MaxTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p463_model.core.parameters.k:ℝ) (p463_model.core.parameters.A:ℝ)
      (p463_model.core.parameters.d:ℝ) (pairOrbitRow P) p463_model.core.orders p463_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p463_model.core.orders p463_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p463_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p463_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p463_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p463_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p463_model.core.parameters.firstTail:ℝ)+(p463_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p463_model.core.signs i (p463_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p463_numeric300PositiveNoncyclic309d100To31d10Diag0MaxTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Diag0MaxCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Diag0MaxTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p467_supportWords : Array ℕ := #[421720697794160037473135693488291206439711339515527585763257282375914802626117370244818699649391433885162354095521433043358785131000061389708072830659850607209516734654781834899097987591805592948472228513909904813651615408971555585400814544708651895897971700781958554791608062002847244524589719801157400664216163748304994783912120478714994519683929742511395266784285181972033134500670741422664744157965729815706958,
  11510235223960384806759345398286250991364829627953090757898606916954695065066770678907780846278543322540760881638084826815224919141141010333132232900268250691034685654090913051946989932448032026845690562693959816049338343061436135327891027355517904018794386595635169344309925711379215412843816330506822804601403]

private def p467_model : ClippedChartReplay 64 28 9 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p467_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1993226963593/2000000000000:ℚ),(39146820131/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p467_tree : ScopedClippedTree 28 9 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251295134472418417839030867991905150161424608975584362736544724566785448325908105619992184654907568274847638797954950516282413426319142224126035101707107247669664466644854396392229708477757686445915739329127078990911808690180896647192287533678848 (-93618375141743030449/25000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209026017949902415393478546173853862023245901644747726696077314935412705142724248021328881329072803769882725213737211759894175964916629052976566061944906973493255214758856318570113683711126081886173073150778480494682204563017074560962665807601792 (-92401271445398217/25000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246650263340495694471809019094879788494678513823469379492287508132437897763014228781743466479050886147352099623259764459944495986905307375353420154154008740859159253936504196307348022191203288671869368892267805864322147283486968178664527126200579 (-116855787846903600213/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244883265562714073389894564955834923816970775712026739430586279286212104070365631813044451874869380310822780664095920878007285134853018737933971858038062223628550970006919857116004101756217735728419495718710916793638021966723139018125788186308867 (-373735004998094964449/100000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3204116770464488495829273739030075114165604668166475198157844206220238422411737802702268038208488058888877874895480728460373305406484343640775819561914000674637968806056040039865416677694641846647612294134293349225218003533916917367338673286721666 (-922599137422121034039/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3199200933105436636054734954669968106539268424643475230623862844963774658002198884851890411191100932964905920786914398070543744467582621441278755052457960844651082645598869382827782367478298328561253712457095909051870212450852902016020032634617986 (-184236732522164187/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3199200933105436636054734954669968106539268424643475230623862844963774658002198884851890411191100932964905920786914398070543750400050409627758295630974610327109117452567365830714200097422837142684781324091133668688903435272914284427514380081561730 (-36847346240338883/10000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246650263340495694471809019094879788494678513823469379492287508132437897763014228781743466479050886147352099623259764459944495517540298203219189804176700208881646012987071990039606836915280505793191819437233105003460916847449303841182837568893190 (-74787704147650034901/20000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3204545529001909287805051951878452020525499718216282275075253972526646207974074952259470845233363791880115290442837267589302347232810383458163613781036216234156960282881694598976923297569750928645155773281185042841645129443030886439541989094723712 (-184544520437205139/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247822088736279979336988943272819174331096177291654646607583936463321585392529046820860327886898164044349909247429551928966961758281233012965530282499052954108869552637140536499175454069909967821586954306653762979279913858321927257555604473512200 (-93518372178605349/25000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244883265562714073389894564955834923816970775712026739430586279286212104070365631813044451874869380310822780662428958593988577942090284267072173945722513549321246030168303560591505091863762960338600092343701671522787642257272642528907951289872512 (-18686750228611523/5000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3220466507431527439825654038576109666424812526965607329665088087422924139021579775266844006414599322899290356133644858054582633789805288789701103479882021505090282522683299104856074165700006410590930738007698501279378539044993658801638103382454402 (-185461382771170141/50000000000000000:ℚ) true))))

private theorem p467_cap_checked : ∀ j,ClippedCapPowers.Valid (p467_model.capPower j) (p467_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem p467_support_checked : ∀ j,((p467_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 28,((p467_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p467_packedTree0 : ScopedClippedTree 28 9 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251295134472418417839030867991905150161424608975584362736544724566785448325908105619992184654907568274847638797954950516282413426319142224126035101707107247669664466644854396392229708477757686445915739329127078990911808690180896647192287533678848 (-93618375141743030449/25000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209026017949902415393478546173853862023245901644747726696077314935412705142724248021328881329072803769882725213737211759894175964916629052976566061944906973493255214758856318570113683711126081886173073150778480494682204563017074560962665807601792 (-92401271445398217/25000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246650263340495694471809019094879788494678513823469379492287508132437897763014228781743466479050886147352099623259764459944495986905307375353420154154008740859159253936504196307348022191203288671869368892267805864322147283486968178664527126200579 (-116855787846903600213/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244883265562714073389894564955834923816970775712026739430586279286212104070365631813044451874869380310822780664095920878007285134853018737933971858038062223628550970006919857116004101756217735728419495718710916793638021966723139018125788186308867 (-373735004998094964449/100000000000000000000:ℚ) true)))

private theorem p467_packedTree0OK : p467_packedTree0.check p467_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p467_packedTree1 : ScopedClippedTree 28 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3204116770464488495829273739030075114165604668166475198157844206220238422411737802702268038208488058888877874895480728460373305406484343640775819561914000674637968806056040039865416677694641846647612294134293349225218003533916917367338673286721666 (-922599137422121034039/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3199200933105436636054734954669968106539268424643475230623862844963774658002198884851890411191100932964905920786914398070543744467582621441278755052457960844651082645598869382827782367478298328561253712457095909051870212450852902016020032634617986 (-184236732522164187/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3199200933105436636054734954669968106539268424643475230623862844963774658002198884851890411191100932964905920786914398070543750400050409627758295630974610327109117452567365830714200097422837142684781324091133668688903435272914284427514380081561730 (-36847346240338883/10000000000000000:ℚ) true)))

private theorem p467_packedTree1OK : p467_packedTree1.check p467_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p467_packedTree2 : ScopedClippedTree 28 9 :=
  .split 0 true p467_packedTree0 p467_packedTree1

private theorem p467_packedTree2OK : p467_packedTree2.check p467_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p467_packedTree0OK,p467_packedTree1OK⟩

private def p467_packedTree3 : ScopedClippedTree 28 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246650263340495694471809019094879788494678513823469379492287508132437897763014228781743466479050886147352099623259764459944495517540298203219189804176700208881646012987071990039606836915280505793191819437233105003460916847449303841182837568893190 (-74787704147650034901/20000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3204545529001909287805051951878452020525499718216282275075253972526646207974074952259470845233363791880115290442837267589302347232810383458163613781036216234156960282881694598976923297569750928645155773281185042841645129443030886439541989094723712 (-184544520437205139/50000000000000000:ℚ) true))

private theorem p467_packedTree3OK : p467_packedTree3.check p467_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p467_packedTree4 : ScopedClippedTree 28 9 :=
  .split 1 true p467_packedTree2 p467_packedTree3

private theorem p467_packedTree4OK : p467_packedTree4.check p467_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p467_packedTree2OK,p467_packedTree3OK⟩

private def p467_packedTree5 : ScopedClippedTree 28 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247822088736279979336988943272819174331096177291654646607583936463321585392529046820860327886898164044349909247429551928966961758281233012965530282499052954108869552637140536499175454069909967821586954306653762979279913858321927257555604473512200 (-93518372178605349/25000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244883265562714073389894564955834923816970775712026739430586279286212104070365631813044451874869380310822780662428958593988577942090284267072173945722513549321246030168303560591505091863762960338600092343701671522787642257272642528907951289872512 (-18686750228611523/5000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3220466507431527439825654038576109666424812526965607329665088087422924139021579775266844006414599322899290356133644858054582633789805288789701103479882021505090282522683299104856074165700006410590930738007698501279378539044993658801638103382454402 (-185461382771170141/50000000000000000:ℚ) true)))

private theorem p467_packedTree5OK : p467_packedTree5.check p467_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p467_packedTree6 : ScopedClippedTree 28 9 :=
  .split 2 true p467_packedTree4 p467_packedTree5

private theorem p467_packedTree6OK : p467_packedTree6.check p467_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p467_packedTree4OK,p467_packedTree5OK⟩

private theorem p467_tree_checked : p467_tree.check p467_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p467_tree=p467_packedTree6 from rfl]
  exact p467_packedTree6OK

private theorem p467_numeric300PositiveNoncyclic309d100To31d10Off01MaxTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p467_model.core.parameters p X p467_model.core.orders p467_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p467_model.core.signs i (p467_model.core.orders i 0))
    (bank : p467_tree.BanksSound p467_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p467_model.core.orders p467_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p467_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p467_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p467_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p467_cap_checked,fun j => Fin.elim0 j⟩ ranges p467_tree bank p467_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Off01MaxTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p467_model.core.parameters.k:ℝ) (p467_model.core.parameters.A:ℝ)
      (p467_model.core.parameters.d:ℝ) (pairOrbitRow P) p467_model.core.orders p467_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p467_model.core.orders p467_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p467_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p467_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p467_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p467_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p467_model.core.parameters.firstTail:ℝ)+(p467_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p467_model.core.signs i (p467_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p467_numeric300PositiveNoncyclic309d100To31d10Off01MaxTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Off01MaxCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Off01MaxTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p469_supportWords : Array ℕ := #[839053636173522579220857302594163221336954779849662930577856646229748493798014847699651032912304015220798596219977145721513991340286501533681399527720649684733475086880462176739974822741498318180130950595320566371258423886008697546833548148106869441878643893236170803735523948605941169590677034721414406886855966426227749737743412434515279587018176731161602556687990235869154033970025107678416160941126087185251211,
  513017389347863854568742800792718255217669587629366183528310531841881336980539986349926597146223196803872371762794013424186119577978582134860505038903811949811538178409544464524934140863071041845097553136270620921188859728115321531215182866239975537769092795212804717461218784854064007808934489092117575535502408212091714971583938215899996629824006411834138756569630384978238416886013073867005265979814171028247627,
  12821423795293537660903980091881394654800317822059034851205156233287822174033518525096226324510620354091745233210120762707220058145280689059124248178925444825489941125189865133540065982242016516918737109919822338857836639069053412316701582481699621972238114412400170252066626297256996784050659850865334851092515958687078204486684686960328381605281681203648762796736325760800912921715164205]

private def p469_model : ClippedChartReplay 64 47 9 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p469_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p469_tree : ScopedClippedTree 47 9 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249029832850435862090351649497996462597063209338585996527587217235812488419747349520759356875447910033745958776512487084609644868944419809990859789527181031124239135224496737047948565502652516448465964350835592372959328485977693599246741618532483 (-187106296912871247/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249029832850435862090351649497996462597063209338585996527587217235812488419747349520759356875447910033745958776512487084609644868944419809990859789527181031939334573596822324047657204877963025216348993739774457719212420783232990207954549974917248 (-187106297513994897/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246357131174763069594870756871653565656004500119415809695503995350419703127128840288391034808650863799889780220634985485006048016001912618392388786975929311314630686054071703130593214333583083708972660826001562106259058436784075366238019742466307 (-37390475664032273/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246806232365590068469923956563253923708073770942652817702931415716644889960406660773304105422375803005157397712423351761354051816917192763318555078414747034308318164096890038202077684572563691021110100555656887837643539683563342758913846879068291 (-186978241332154059/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249709709853275823007963233629601742339914551486365477026573877351621241008266936290663537618462041274112228522553828783507039039178075230949789121929592746684231641082780271217660798725608246419389180043793093422284400660960431579702632154530052 (-187145448899751599/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247069671029551590430905639083901495818441407134285280146337255590006117493170455682416226672074849444846294103799331362522979675185990645114889325519870099220745850042251708051291208820791041293712632779882947796159042213253425265245233886134532 (-23374176512024041/6250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248542286388894131745942505092265603209527918954374155977135588308311936884929335543819294424169648885710828039432025618745731805383556797058072764721932400186637407779821550402834063889736791028218733026592739475712220234486605476735491945136388 (-7483128666328887/2000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3204013598569298474086697745084208027024495441519363132475160008438030568387539955322831425693527651063775538298907779247282256135191826844284308642169278551877683830307299933826760823122775748745350940903487210479789637747105908475486477594382465 (-57660588953657747389/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3224289129033695517011701904321383877356473968916668240137554631084332730080915057728656669069621364486948875558498447923415521616163005908974033486541318326754862822087025148253788233222545580212936241930985446529533384191601138369572946282414342 (-185681518686142503/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249460675142366523084215158952668670776340628808020574592306472314332940673787160202024346934863589026673106721014882545661118137827602223427277631058136072205229387586455099331049351501559344385785548348305361176781777943810301346227791445229831 (-187131106875388529/50000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244211775671777991106226721138334990654649851252556706000504395421530959045702080272365335883331300977380251193562494352956911686973609365605688553490908406908580605182206382557202075095864432437701083096815649149874666450741553650840952611963011 (-5838400932712423/1562500000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245586480616069075197935329032027129702252573928852055565826704081534814438283856583429603186331429105035165439444099013851979676484542299411702064539134951970298203817822448498863409076726143903048843509181161660325372021493953132268881286136068 (-29204375186966734127/7812500000000000000:ℚ) true))))

private theorem p469_cap_checked : ∀ j,ClippedCapPowers.Valid (p469_model.capPower j) (p469_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def p469_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤47) (j : Fin n) :
    Fin 47 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p469_supportThrough32 : ∀ j : Fin 32,((p469_model.core.support (p469_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p469_model.core.support (p469_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p469_supportThrough47 : ∀ j : Fin 15,((p469_model.core.support (p469_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 15,((p469_model.core.support (p469_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p469_support_checked : ∀ j,((p469_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p469_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p469_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h47 : j.val<47
  · let offset : Fin 15 := ⟨j.val-32,by omega⟩
    have atIndex : p469_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p469_supportThrough47 offset
    rwa [atIndex] at valid
  omega

private def p469_packedTree0 : ScopedClippedTree 47 9 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249029832850435862090351649497996462597063209338585996527587217235812488419747349520759356875447910033745958776512487084609644868944419809990859789527181031124239135224496737047948565502652516448465964350835592372959328485977693599246741618532483 (-187106296912871247/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249029832850435862090351649497996462597063209338585996527587217235812488419747349520759356875447910033745958776512487084609644868944419809990859789527181031939334573596822324047657204877963025216348993739774457719212420783232990207954549974917248 (-187106297513994897/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246357131174763069594870756871653565656004500119415809695503995350419703127128840288391034808650863799889780220634985485006048016001912618392388786975929311314630686054071703130593214333583083708972660826001562106259058436784075366238019742466307 (-37390475664032273/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246806232365590068469923956563253923708073770942652817702931415716644889960406660773304105422375803005157397712423351761354051816917192763318555078414747034308318164096890038202077684572563691021110100555656887837643539683563342758913846879068291 (-186978241332154059/50000000000000000:ℚ) true)))

private theorem p469_packedTree0OK : p469_packedTree0.check p469_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p469_packedTree1 : ScopedClippedTree 47 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249709709853275823007963233629601742339914551486365477026573877351621241008266936290663537618462041274112228522553828783507039039178075230949789121929592746684231641082780271217660798725608246419389180043793093422284400660960431579702632154530052 (-187145448899751599/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247069671029551590430905639083901495818441407134285280146337255590006117493170455682416226672074849444846294103799331362522979675185990645114889325519870099220745850042251708051291208820791041293712632779882947796159042213253425265245233886134532 (-23374176512024041/6250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248542286388894131745942505092265603209527918954374155977135588308311936884929335543819294424169648885710828039432025618745731805383556797058072764721932400186637407779821550402834063889736791028218733026592739475712220234486605476735491945136388 (-7483128666328887/2000000000000000:ℚ) true)))

private theorem p469_packedTree1OK : p469_packedTree1.check p469_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p469_packedTree2 : ScopedClippedTree 47 9 :=
  .split 0 true p469_packedTree0 p469_packedTree1

private theorem p469_packedTree2OK : p469_packedTree2.check p469_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree0OK,p469_packedTree1OK⟩

private def p469_packedTree3 : ScopedClippedTree 47 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3204013598569298474086697745084208027024495441519363132475160008438030568387539955322831425693527651063775538298907779247282256135191826844284308642169278551877683830307299933826760823122775748745350940903487210479789637747105908475486477594382465 (-57660588953657747389/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3224289129033695517011701904321383877356473968916668240137554631084332730080915057728656669069621364486948875558498447923415521616163005908974033486541318326754862822087025148253788233222545580212936241930985446529533384191601138369572946282414342 (-185681518686142503/50000000000000000:ℚ) true))

private theorem p469_packedTree3OK : p469_packedTree3.check p469_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p469_packedTree4 : ScopedClippedTree 47 9 :=
  .split 1 true p469_packedTree2 p469_packedTree3

private theorem p469_packedTree4OK : p469_packedTree4.check p469_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree2OK,p469_packedTree3OK⟩

private def p469_packedTree5 : ScopedClippedTree 47 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249460675142366523084215158952668670776340628808020574592306472314332940673787160202024346934863589026673106721014882545661118137827602223427277631058136072205229387586455099331049351501559344385785548348305361176781777943810301346227791445229831 (-187131106875388529/50000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244211775671777991106226721138334990654649851252556706000504395421530959045702080272365335883331300977380251193562494352956911686973609365605688553490908406908580605182206382557202075095864432437701083096815649149874666450741553650840952611963011 (-5838400932712423/1562500000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245586480616069075197935329032027129702252573928852055565826704081534814438283856583429603186331429105035165439444099013851979676484542299411702064539134951970298203817822448498863409076726143903048843509181161660325372021493953132268881286136068 (-29204375186966734127/7812500000000000000:ℚ) true)))

private theorem p469_packedTree5OK : p469_packedTree5.check p469_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p469_packedTree6 : ScopedClippedTree 47 9 :=
  .split 2 true p469_packedTree4 p469_packedTree5

private theorem p469_packedTree6OK : p469_packedTree6.check p469_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree4OK,p469_packedTree5OK⟩

private theorem p469_tree_checked : p469_tree.check p469_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p469_tree=p469_packedTree6 from rfl]
  exact p469_packedTree6OK

private theorem p469_numeric300PositiveNoncyclic309d100To31d10Off02MinTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p469_model.core.parameters p X p469_model.core.orders p469_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p469_model.core.signs i (p469_model.core.orders i 0))
    (bank : p469_tree.BanksSound p469_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p469_model.core.orders p469_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p469_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p469_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p469_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p469_cap_checked,fun j => Fin.elim0 j⟩ ranges p469_tree bank p469_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Off02MinTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p469_model.core.parameters.k:ℝ) (p469_model.core.parameters.A:ℝ)
      (p469_model.core.parameters.d:ℝ) (pairOrbitRow P) p469_model.core.orders p469_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p469_model.core.orders p469_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p469_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p469_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p469_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p469_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p469_model.core.parameters.firstTail:ℝ)+(p469_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p469_model.core.signs i (p469_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p469_numeric300PositiveNoncyclic309d100To31d10Off02MinTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Off02MinCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Off02MinTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p475_supportWords : Array ℕ := #[864746761307534259437158198850750082157949328536552252340965288899981963160523593812395277872412231618132728291531538205344945725488477354235631058240461637462285569948476746599476210881897106732737020638641285866576849890012067066790121182818952437997849384216220680019514964640335801215440134672957706391761079491207041224534139343280465557662351709228234305949306431548635879050396396544372318700406737269800270,
  421720697794160037473135693702733185232712426819181248845399325886264346399834989939210128809713753433849593591139585930249733686555366998030640658081779695450230784212323298980573629568716309090340627951039421494835296342738809764496464100102497425926734593888207344862003003825535391075649024034425252900220113092879818055235367600201032808394783534117165837604150768800122183037885630279432851381548150107125767,
  706216209629405247713427008738963978318081481630774009798903337922296225747086232800541295594572313236889956172819301469923927294]

private def p475_model : ClippedChartReplay 64 37 9 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p475_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1993226963593/2000000000000:ℚ),(39146820131/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p475_tree : ScopedClippedTree 37 9 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250941078534190803590919893389823139733692456911276544504164111678739086011063475096846506410605007810932028591880310714021887061885063911322498342156556472173455057132416904338357017727739850299794795792481281173404302198073871484334446823997696 (-23402045788909881/6250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246710275470391355520869506522026191809273906439911456040746251372195894604757472305358304227758682118527583353896525533278563749557964730714829461007083376365664261779540670659748422432082352004902512652851529683455766592709834057209121216114816 (-186972716681158599/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219709922215778272890181646879723524454437199983946241647385108001862119210243512499236089997255542995074191901514883818076878972631665698792268965744129818467576510314303048297974334791715452444460193662000248324995914274968550284000376249778433 (-185417808401139697/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3238414770624192593478331624290925686377165097775891706492938301859096864997548963166769402628442689191508118968168091813026326340959511120955653123240364606661608397455743771079429429166447745277315322702666052264527192796381944263128651408212227 (-46623748016888109/12500000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246863743990073479731999658257970358881172678121797029105039021111635305540987500121207847255860782384230932350757304507671155699704417704121054906302883263352139089268291086044489345712244369471087114382001125949506338360298210732155259242713218 (-93490776960363823/25000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208490388853036102509867553459627044442215604441140724431989663012839488779198506612647100398187292066902473424081108852763433344437639628445526435329206705173206139567687073270944677634184592761365510372129418962632412963202911669523588324208770 (-92385849020322121/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3238553809143890728458186441001936689107905718645889353634963885737269938593296419955412334143567622763510558457984635969441240348737958859480979808321503808178857494068372702185570987631469468356000410277965758055041449127787482637697634175418629 (-23312874577335897/6250000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3235820730681283106984053422806209599039512332404940751645781163549580796383349340558884930760415301707870707980721131787140092295204704354948038331385844817243609241511850803549986705986000293379123900992637234252110260517956869588931719694254342 (-186345607680022269/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3235475869309832146040748634659531554751236558250775655460111694090928917788378527246444891564909691303006611497728771785239030333433219384363514497854925386452251839251496074898357334987572792864961275046317450547669022450807067208101874635505927 (-186325743417243887/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250651801314302227681163482626403756785660541040926300464900030671673158432110989801609303354547701344464867860406803200636440820053871833710024830128528394779590323200165637880254253696654717777357157302010239184447932308477423531446856789393672 (-93599853047411911/25000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3236066978370534415419687675989567199433335635798656376995481245403824785256922044588516803402421223068855163254953426310876692650417898067487868798696649261998904289479063214384781370340267608929638633616999958209133683716913787189524013838369027 (-46589947212447409/12500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3234402188751481862427747661942882906199971696755246846291342060119977834325493133354462624834644062003803481581893650356231896965313684110299998300844883302174229022863400561955345851880798926102017495658344603610128784814718116793000646377488514 (-23282989295924067/6250000000000000:ℚ) true))))

private theorem p475_cap_checked : ∀ j,ClippedCapPowers.Valid (p475_model.capPower j) (p475_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def p475_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p475_supportThrough32 : ∀ j : Fin 32,((p475_model.core.support (p475_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p475_model.core.support (p475_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p475_supportThrough37 : ∀ j : Fin 5,((p475_model.core.support (p475_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 5,((p475_model.core.support (p475_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p475_support_checked : ∀ j,((p475_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p475_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p475_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : p475_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p475_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private def p475_packedTree0 : ScopedClippedTree 37 9 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250941078534190803590919893389823139733692456911276544504164111678739086011063475096846506410605007810932028591880310714021887061885063911322498342156556472173455057132416904338357017727739850299794795792481281173404302198073871484334446823997696 (-23402045788909881/6250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246710275470391355520869506522026191809273906439911456040746251372195894604757472305358304227758682118527583353896525533278563749557964730714829461007083376365664261779540670659748422432082352004902512652851529683455766592709834057209121216114816 (-186972716681158599/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219709922215778272890181646879723524454437199983946241647385108001862119210243512499236089997255542995074191901514883818076878972631665698792268965744129818467576510314303048297974334791715452444460193662000248324995914274968550284000376249778433 (-185417808401139697/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3238414770624192593478331624290925686377165097775891706492938301859096864997548963166769402628442689191508118968168091813026326340959511120955653123240364606661608397455743771079429429166447745277315322702666052264527192796381944263128651408212227 (-46623748016888109/12500000000000000:ℚ) true)))

private theorem p475_packedTree0OK : p475_packedTree0.check p475_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p475_packedTree1 : ScopedClippedTree 37 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246863743990073479731999658257970358881172678121797029105039021111635305540987500121207847255860782384230932350757304507671155699704417704121054906302883263352139089268291086044489345712244369471087114382001125949506338360298210732155259242713218 (-93490776960363823/25000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208490388853036102509867553459627044442215604441140724431989663012839488779198506612647100398187292066902473424081108852763433344437639628445526435329206705173206139567687073270944677634184592761365510372129418962632412963202911669523588324208770 (-92385849020322121/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3238553809143890728458186441001936689107905718645889353634963885737269938593296419955412334143567622763510558457984635969441240348737958859480979808321503808178857494068372702185570987631469468356000410277965758055041449127787482637697634175418629 (-23312874577335897/6250000000000000:ℚ) true)))

private theorem p475_packedTree1OK : p475_packedTree1.check p475_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p475_packedTree2 : ScopedClippedTree 37 9 :=
  .split 0 true p475_packedTree0 p475_packedTree1

private theorem p475_packedTree2OK : p475_packedTree2.check p475_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p475_packedTree0OK,p475_packedTree1OK⟩

private def p475_packedTree3 : ScopedClippedTree 37 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3235820730681283106984053422806209599039512332404940751645781163549580796383349340558884930760415301707870707980721131787140092295204704354948038331385844817243609241511850803549986705986000293379123900992637234252110260517956869588931719694254342 (-186345607680022269/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3235475869309832146040748634659531554751236558250775655460111694090928917788378527246444891564909691303006611497728771785239030333433219384363514497854925386452251839251496074898357334987572792864961275046317450547669022450807067208101874635505927 (-186325743417243887/50000000000000000:ℚ) true))

private theorem p475_packedTree3OK : p475_packedTree3.check p475_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p475_packedTree4 : ScopedClippedTree 37 9 :=
  .split 1 true p475_packedTree2 p475_packedTree3

private theorem p475_packedTree4OK : p475_packedTree4.check p475_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p475_packedTree2OK,p475_packedTree3OK⟩

private def p475_packedTree5 : ScopedClippedTree 37 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250651801314302227681163482626403756785660541040926300464900030671673158432110989801609303354547701344464867860406803200636440820053871833710024830128528394779590323200165637880254253696654717777357157302010239184447932308477423531446856789393672 (-93599853047411911/25000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3236066978370534415419687675989567199433335635798656376995481245403824785256922044588516803402421223068855163254953426310876692650417898067487868798696649261998904289479063214384781370340267608929638633616999958209133683716913787189524013838369027 (-46589947212447409/12500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3234402188751481862427747661942882906199971696755246846291342060119977834325493133354462624834644062003803481581893650356231896965313684110299998300844883302174229022863400561955345851880798926102017495658344603610128784814718116793000646377488514 (-23282989295924067/6250000000000000:ℚ) true)))

private theorem p475_packedTree5OK : p475_packedTree5.check p475_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p475_packedTree6 : ScopedClippedTree 37 9 :=
  .split 2 true p475_packedTree4 p475_packedTree5

private theorem p475_packedTree6OK : p475_packedTree6.check p475_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p475_packedTree4OK,p475_packedTree5OK⟩

private theorem p475_tree_checked : p475_tree.check p475_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p475_tree=p475_packedTree6 from rfl]
  exact p475_packedTree6OK

private theorem p475_numeric300PositiveNoncyclic309d100To31d10Off10MaxTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p475_model.core.parameters p X p475_model.core.orders p475_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p475_model.core.signs i (p475_model.core.orders i 0))
    (bank : p475_tree.BanksSound p475_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p475_model.core.orders p475_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p475_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p475_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p475_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p475_cap_checked,fun j => Fin.elim0 j⟩ ranges p475_tree bank p475_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Off10MaxTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p475_model.core.parameters.k:ℝ) (p475_model.core.parameters.A:ℝ)
      (p475_model.core.parameters.d:ℝ) (pairOrbitRow P) p475_model.core.orders p475_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p475_model.core.orders p475_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p475_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p475_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p475_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p475_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p475_model.core.parameters.firstTail:ℝ)+(p475_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p475_model.core.signs i (p475_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p475_numeric300PositiveNoncyclic309d100To31d10Off10MaxTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Off10MaxCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Off10MaxTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p477_supportWords : Array ℕ := #[865093343263365627167477915769533193349533799108838752810895268407700874393880993202800109277432823890425951366640393902185194829972864947108234430447199455771484375807176873637708765819114001939308961734786633138170796046435234404600281545838248071587339780594185684090679078245443929672170958149223072330385884809287606479691846167166232636374740065472159035358028071170335090128995981750267812242054690104786254,
  432141600179106764205683913074824938025426268024969751743809527510523194812555756712519970030399870163009707186501642639831415239107241877091404402689247234823983704918743846274129082516884236745428808798552695417372343379379649080216582396977506590521560167514620480634362325583336762301613989650506388950108579581976174563412459309184241108328376504572302908589863743682621432075356530868666510562203126388499581,
  105407022050607083992952634565190053636886962460397872276360245478363613812881409593755244516053684436214822109153280012713773473982899169840342456764004126]

private def p477_model : ClippedChartReplay 64 38 8 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p477_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p477_tree : ScopedClippedTree 38 8 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245852810489413172825582985058373873840021808753714756590528740283521380757847526787654413466396742321774006762963684952680088287485990638337373063137620641008370172530725042811406920069000763228163741765794638822699433580004461792632234664657152 (-93461668331649099/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3217313917092138896441644960320078704538975138098219096703355082886694101831601535337438614276359834032695558460490197508373378209334322391842680008846892611391623150626149440715280910440468073699228035270980138810200766650330931503383714930475136 (-185279831230197639/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243349179445318415289161591788960592273400454389598228666085188609146947908033697098802422981040971075868888338608329055338046448992891690084446461361224576133761851200876487095262741008814596777351739206693055446017825137203099797287410130878723 (-186779159927684427/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3239120460136029178641615783660368665081159357711028074152593320289126277201683389755694995901930619449181355254091907543967616002530707268488745867770845380836051128630212480629075949706528197840867278749254710917446211422752763215074925042336003 (-186535632683998323/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219717632107466149443550989911073916388538063231987086359176383405422679142189976763486396181000150731487349527765850793405485155507091173936307542261719300077684692199498998917732308533461297314058536124553818820731030101532940911311346637897858 (-185418252626390079/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3214416586680258184716456873259511295028919691310908231520546342922958978199200289532673759171107660226940294301874176500002098478892051018289377593593641751835514698450159891781892766188442466417142357178616420871839618370806821731261591073800322 (-46278243828677337/12500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3206318778043221855659655883861851621954736866726021556788739166144971878038936181738956057583421651937181609894111527211814537893356457321446149916702995488144071383683533542702312382645020367069677912099785450786267132736184284062332849618718850 (-184646636826709761/50000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3228038115960857344629597303467298697052001494490582619756137906199895308559402924466365926373007671130976488213996816763981130522048641182148662815764265838045675408096027252502250295683604665579028591017964184153204527327578409105113936037437701 (-11618588728619685399/3125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3233343354944017314522050410532783188638228737703019028386643308080851310575819063460714100303677804919808125154860664049700553336093136530242222093977557260371053880905092679650385334073793521680319633689652998328799812174859838777136013286994048 (-931014689855253494127/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3229508022439335972742515096872568962950806652028931585492839602801287239973120636443161639361993946295611623704944657078599267884350701329474383192194521411041846274684823598172542933547059992881400526035744057733841045716798451842950297876009223 (-9299103301259616501/2500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3224628051704792380897557289403603394476268948236892097791949868605764291585755793617945539423840819107249148949274189743700406369508109978523259052583342311269110595448271914878929537354814728679847576184342749184368025568991954247697761382797569 (-928505191237874119149/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3158684045750610590071630470575232888990834204627845591221533635191175670784753631069496201212134956709544240072485214859929843640237745581246791896751550616026612581497513992468134728022909826360198434596510299048524462811966639800060057381888130 (-181903432003663779/50000000000000000:ℚ) true))))

private theorem p477_cap_checked : ∀ j,ClippedCapPowers.Valid (p477_model.capPower j) (p477_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def p477_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p477_supportThrough32 : ∀ j : Fin 32,((p477_model.core.support (p477_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p477_model.core.support (p477_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p477_supportThrough38 : ∀ j : Fin 6,((p477_model.core.support (p477_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 6,((p477_model.core.support (p477_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p477_support_checked : ∀ j,((p477_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p477_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p477_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : p477_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p477_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private def p477_packedTree0 : ScopedClippedTree 38 8 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245852810489413172825582985058373873840021808753714756590528740283521380757847526787654413466396742321774006762963684952680088287485990638337373063137620641008370172530725042811406920069000763228163741765794638822699433580004461792632234664657152 (-93461668331649099/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3217313917092138896441644960320078704538975138098219096703355082886694101831601535337438614276359834032695558460490197508373378209334322391842680008846892611391623150626149440715280910440468073699228035270980138810200766650330931503383714930475136 (-185279831230197639/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243349179445318415289161591788960592273400454389598228666085188609146947908033697098802422981040971075868888338608329055338046448992891690084446461361224576133761851200876487095262741008814596777351739206693055446017825137203099797287410130878723 (-186779159927684427/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3239120460136029178641615783660368665081159357711028074152593320289126277201683389755694995901930619449181355254091907543967616002530707268488745867770845380836051128630212480629075949706528197840867278749254710917446211422752763215074925042336003 (-186535632683998323/50000000000000000:ℚ) true)))

private theorem p477_packedTree0OK : p477_packedTree0.check p477_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p477_packedTree1 : ScopedClippedTree 38 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219717632107466149443550989911073916388538063231987086359176383405422679142189976763486396181000150731487349527765850793405485155507091173936307542261719300077684692199498998917732308533461297314058536124553818820731030101532940911311346637897858 (-185418252626390079/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3214416586680258184716456873259511295028919691310908231520546342922958978199200289532673759171107660226940294301874176500002098478892051018289377593593641751835514698450159891781892766188442466417142357178616420871839618370806821731261591073800322 (-46278243828677337/12500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3206318778043221855659655883861851621954736866726021556788739166144971878038936181738956057583421651937181609894111527211814537893356457321446149916702995488144071383683533542702312382645020367069677912099785450786267132736184284062332849618718850 (-184646636826709761/50000000000000000:ℚ) true)))

private theorem p477_packedTree1OK : p477_packedTree1.check p477_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p477_packedTree2 : ScopedClippedTree 38 8 :=
  .split 0 true p477_packedTree0 p477_packedTree1

private theorem p477_packedTree2OK : p477_packedTree2.check p477_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p477_packedTree0OK,p477_packedTree1OK⟩

private def p477_packedTree3 : ScopedClippedTree 38 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3228038115960857344629597303467298697052001494490582619756137906199895308559402924466365926373007671130976488213996816763981130522048641182148662815764265838045675408096027252502250295683604665579028591017964184153204527327578409105113936037437701 (-11618588728619685399/3125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3233343354944017314522050410532783188638228737703019028386643308080851310575819063460714100303677804919808125154860664049700553336093136530242222093977557260371053880905092679650385334073793521680319633689652998328799812174859838777136013286994048 (-931014689855253494127/250000000000000000000:ℚ) true))

private theorem p477_packedTree3OK : p477_packedTree3.check p477_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p477_packedTree4 : ScopedClippedTree 38 8 :=
  .split 1 true p477_packedTree2 p477_packedTree3

private theorem p477_packedTree4OK : p477_packedTree4.check p477_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p477_packedTree2OK,p477_packedTree3OK⟩

private def p477_packedTree5 : ScopedClippedTree 38 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3229508022439335972742515096872568962950806652028931585492839602801287239973120636443161639361993946295611623704944657078599267884350701329474383192194521411041846274684823598172542933547059992881400526035744057733841045716798451842950297876009223 (-9299103301259616501/2500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3224628051704792380897557289403603394476268948236892097791949868605764291585755793617945539423840819107249148949274189743700406369508109978523259052583342311269110595448271914878929537354814728679847576184342749184368025568991954247697761382797569 (-928505191237874119149/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3158684045750610590071630470575232888990834204627845591221533635191175670784753631069496201212134956709544240072485214859929843640237745581246791896751550616026612581497513992468134728022909826360198434596510299048524462811966639800060057381888130 (-181903432003663779/50000000000000000:ℚ) true)))

private theorem p477_packedTree5OK : p477_packedTree5.check p477_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p477_packedTree6 : ScopedClippedTree 38 8 :=
  .split 2 true p477_packedTree4 p477_packedTree5

private theorem p477_packedTree6OK : p477_packedTree6.check p477_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p477_packedTree4OK,p477_packedTree5OK⟩

private theorem p477_tree_checked : p477_tree.check p477_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p477_tree=p477_packedTree6 from rfl]
  exact p477_packedTree6OK

private theorem p477_numeric300PositiveNoncyclic309d100To31d10Diag1MinTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p477_model.core.parameters p X p477_model.core.orders p477_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p477_model.core.signs i (p477_model.core.orders i 0))
    (bank : p477_tree.BanksSound p477_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p477_model.core.orders p477_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p477_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p477_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p477_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p477_cap_checked,fun j => Fin.elim0 j⟩ ranges p477_tree bank p477_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Diag1MinTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p477_model.core.parameters.k:ℝ) (p477_model.core.parameters.A:ℝ)
      (p477_model.core.parameters.d:ℝ) (pairOrbitRow P) p477_model.core.orders p477_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p477_model.core.orders p477_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p477_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p477_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p477_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p477_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p477_model.core.parameters.firstTail:ℝ)+(p477_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p477_model.core.signs i (p477_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p477_numeric300PositiveNoncyclic309d100To31d10Diag1MinTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Diag1MinCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Diag1MinTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p479_supportWords : Array ℕ := #[421720697794160037473135693494772024182698908017963964380445972801855368249517048540237142547473873363237747217423645062417742266853370337805600787899551676794162304855922001104102788043180238826324199556660449186764870345275081269485624475439374403167096523097913337614372325447647293304789103111174431999605412735635611863367946986788232426849818551551158304610729956470647185168423278720129326739250586145477163,
  951548703891972011317012173803194574126066823921324990286900894237126018855029931866386985669673627710782669201477313326895033068983548835371501509796395852989764493824214081202110793990992960026832894510420926839138515211114530211625527500179078710088372706366542918359662813243365586099753853800087818796091414431950799605530243906646246955116275881007633555927656257717661176456356816830522636467401105599223552,
  267874182919656897902211503095129877040603985097161702137893534090534309010284]

private def p479_model : ClippedChartReplay 64 35 10 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p479_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1993226963593/2000000000000:ℚ),(39146820131/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p479_tree : ScopedClippedTree 35 10 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244372615473039959399758252274613241532192830397600467708524590280538039771133741395330628640185281523985346176011138216181293308911796515734193638000136205544778246192605865961490856009099030418305148880097660813948932796804810310703929861374081 (-93419048713732073/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248190783049941709759788037592870654298254922743858533466360495645487667084673941112841849680572317140118100172216640363200001267849082179598981908618942333366473964236440803711524165405670312970511349304470667973819295501744134968903916055036162 (-187057977492525309/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249939834492004007978692992832569588791070353321420059263092049615052093396792703822420977548478403844616169910786859176710570865839868070761081168406924271924918028600988871274644168202468694148184942214830660801222979458787057568303869905080579 (-58487094827437287969/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249252039222024927093672657342519070571078752399225265024371500891891848565499460463914390706245737693645154008418789912811105612527109199558440250016512820282796369388866722465467324918583028268499624421579782125342069474336574453034071914537219 (-58474718163952188069/15625000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247518798267309461907409229191098496027261593741227140382584814925158227798530283645885121821207001930868689200935169100599249942290892820763540458790356699398337402360449616449650824350723562831751511056065549062458231981517326956275764736909442 (-2337740988082053/625000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247575658718508703119869165922596374853219889532891236901358541426690892834354022603666606737660828360392696555330011036129228091548920991234302428318737655839722389110117629276422644324130577750421784862230105257461394538611838402692942153896066 (-7480902141656403/2000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247113820578237432198183870567748054143486507742222690380142169619146242464957390900747527444245287483983486612127207601770693769985981484698921900031221999810542495873810401747345147560910370594595468247639971578070377316262069813682848744505474 (-186995958845111287/50000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243163126214482150668656436457258432537249462356729174244618367636150390269703836856417695019916997012379663791204122959942598652469845244121892491751083671196774031747327818146595761727432634273322270531807092976320078256594426364445866119331969 (-186768440421929523/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248886079836158075224111259503153446117820868339067981505849746474769264262209700996948094996937504250034253411733978167764059046507693718965142849366083314021213252270599458859442416666227228353647520791623093786229380479948993249923206530347271 (-58468129674728957897/15625000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251646768046027019907450960968040827728717517170559764304893602299625156508592568483300927263190807747706461798596031713775709483925087445099448802610158635322764997262977443151147601660726921430810248777162389756552871205610891076652667324989705 (-37451400035922957/10000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250877445880833407193826662913771476677711674263506758317875000575642048667521193608352935682053208565314723317288479363911909899211595140718875159182996870569687715494351695796979617188173674380271776747240524768500806196146373084239903082504451 (-29251984345171084129/7812500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248566848645183516013143614290802558718674394522281119609075979507782033967801137819098992387884487926951931112114805794779667774321087702838226404226912307872327371377161300227995135759469691960581193634419251791570255157156746452736936643047554 (-187079632457527311/50000000000000000:ℚ) true))))

private theorem p479_cap_checked : ∀ j,ClippedCapPowers.Valid (p479_model.capPower j) (p479_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def p479_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤35) (j : Fin n) :
    Fin 35 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p479_supportThrough32 : ∀ j : Fin 32,((p479_model.core.support (p479_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p479_model.core.support (p479_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p479_supportThrough35 : ∀ j : Fin 3,((p479_model.core.support (p479_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 3,((p479_model.core.support (p479_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p479_support_checked : ∀ j,((p479_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p479_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p479_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h35 : j.val<35
  · let offset : Fin 3 := ⟨j.val-32,by omega⟩
    have atIndex : p479_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p479_supportThrough35 offset
    rwa [atIndex] at valid
  omega

private def p479_packedTree0 : ScopedClippedTree 35 10 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244372615473039959399758252274613241532192830397600467708524590280538039771133741395330628640185281523985346176011138216181293308911796515734193638000136205544778246192605865961490856009099030418305148880097660813948932796804810310703929861374081 (-93419048713732073/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248190783049941709759788037592870654298254922743858533466360495645487667084673941112841849680572317140118100172216640363200001267849082179598981908618942333366473964236440803711524165405670312970511349304470667973819295501744134968903916055036162 (-187057977492525309/50000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249939834492004007978692992832569588791070353321420059263092049615052093396792703822420977548478403844616169910786859176710570865839868070761081168406924271924918028600988871274644168202468694148184942214830660801222979458787057568303869905080579 (-58487094827437287969/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3249252039222024927093672657342519070571078752399225265024371500891891848565499460463914390706245737693645154008418789912811105612527109199558440250016512820282796369388866722465467324918583028268499624421579782125342069474336574453034071914537219 (-58474718163952188069/15625000000000000000:ℚ) true)))

private theorem p479_packedTree0OK : p479_packedTree0.check p479_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p479_packedTree1 : ScopedClippedTree 35 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247518798267309461907409229191098496027261593741227140382584814925158227798530283645885121821207001930868689200935169100599249942290892820763540458790356699398337402360449616449650824350723562831751511056065549062458231981517326956275764736909442 (-2337740988082053/625000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247575658718508703119869165922596374853219889532891236901358541426690892834354022603666606737660828360392696555330011036129228091548920991234302428318737655839722389110117629276422644324130577750421784862230105257461394538611838402692942153896066 (-7480902141656403/2000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247113820578237432198183870567748054143486507742222690380142169619146242464957390900747527444245287483983486612127207601770693769985981484698921900031221999810542495873810401747345147560910370594595468247639971578070377316262069813682848744505474 (-186995958845111287/50000000000000000:ℚ) true)))

private theorem p479_packedTree1OK : p479_packedTree1.check p479_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p479_packedTree2 : ScopedClippedTree 35 10 :=
  .split 0 true p479_packedTree0 p479_packedTree1

private theorem p479_packedTree2OK : p479_packedTree2.check p479_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree0OK,p479_packedTree1OK⟩

private def p479_packedTree3 : ScopedClippedTree 35 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243163126214482150668656436457258432537249462356729174244618367636150390269703836856417695019916997012379663791204122959942598652469845244121892491751083671196774031747327818146595761727432634273322270531807092976320078256594426364445866119331969 (-186768440421929523/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248886079836158075224111259503153446117820868339067981505849746474769264262209700996948094996937504250034253411733978167764059046507693718965142849366083314021213252270599458859442416666227228353647520791623093786229380479948993249923206530347271 (-58468129674728957897/15625000000000000000:ℚ) true))

private theorem p479_packedTree3OK : p479_packedTree3.check p479_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p479_packedTree4 : ScopedClippedTree 35 10 :=
  .split 1 true p479_packedTree2 p479_packedTree3

private theorem p479_packedTree4OK : p479_packedTree4.check p479_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree2OK,p479_packedTree3OK⟩

private def p479_packedTree5 : ScopedClippedTree 35 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3251646768046027019907450960968040827728717517170559764304893602299625156508592568483300927263190807747706461798596031713775709483925087445099448802610158635322764997262977443151147601660726921430810248777162389756552871205610891076652667324989705 (-37451400035922957/10000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250877445880833407193826662913771476677711674263506758317875000575642048667521193608352935682053208565314723317288479363911909899211595140718875159182996870569687715494351695796979617188173674380271776747240524768500806196146373084239903082504451 (-29251984345171084129/7812500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248566848645183516013143614290802558718674394522281119609075979507782033967801137819098992387884487926951931112114805794779667774321087702838226404226912307872327371377161300227995135759469691960581193634419251791570255157156746452736936643047554 (-187079632457527311/50000000000000000:ℚ) true)))

private theorem p479_packedTree5OK : p479_packedTree5.check p479_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p479_packedTree6 : ScopedClippedTree 35 10 :=
  .split 2 true p479_packedTree4 p479_packedTree5

private theorem p479_packedTree6OK : p479_packedTree6.check p479_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree4OK,p479_packedTree5OK⟩

private theorem p479_tree_checked : p479_tree.check p479_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p479_tree=p479_packedTree6 from rfl]
  exact p479_packedTree6OK

private theorem p479_numeric300PositiveNoncyclic309d100To31d10Diag1MaxTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p479_model.core.parameters p X p479_model.core.orders p479_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p479_model.core.signs i (p479_model.core.orders i 0))
    (bank : p479_tree.BanksSound p479_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p479_model.core.orders p479_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p479_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p479_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p479_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p479_cap_checked,fun j => Fin.elim0 j⟩ ranges p479_tree bank p479_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Diag1MaxTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p479_model.core.parameters.k:ℝ) (p479_model.core.parameters.A:ℝ)
      (p479_model.core.parameters.d:ℝ) (pairOrbitRow P) p479_model.core.orders p479_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p479_model.core.orders p479_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p479_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p479_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p479_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p479_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p479_model.core.parameters.firstTail:ℝ)+(p479_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p479_model.core.signs i (p479_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p479_numeric300PositiveNoncyclic309d100To31d10Diag1MaxTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Diag1MaxCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Diag1MaxTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p481_supportWords : Array ℕ := #[918951554330122006443420175766449626541727097602877259136443517781832747230627124079026177967838773995918095666874807392455658928477771485373792999691467041361605946237117040648371376389947882825066983730164644078078601179651753456106135235399042483840478394032131763158987188728279403234297572305441246407374698501348953794237092124974765584499387110992280269342594354558240837088457731048325853939567029686575976,
  930788123902399447575716032119993884706134529394747396471542422860692447827377244545080281852620505168343393966382728488899645289075728715792596914479668080463227903589878608479766999299727637476342667317964880672701288990248063513062822961770730832553335628892100196087295565084168175240446950718790805804084066022131991188344408726092377879463637665188572627095749596049544241232273651196279210420060397481536239,
  24067871259857765380989526]

private def p481_model : ClippedChartReplay 64 33 10 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p481_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1993226963593/2000000000000:ℚ),(39146820131/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p481_tree : ScopedClippedTree 33 10 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243464098506560079053183580166378231125844568078770501719777194801335312502439973718071601857408484090878645443915486941812785747400670378642147750776248729241575784280938108316908449209615624130356908702896028067438920284229519372731294599606402 (-93392888305890927/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243865976610797900040421900835532296621977258581113540632173232149983994028789390958588649623402823594756967898777763969305968121298907308331704450802807483389542621988191577408411675767855574586219951599022819476511508986097501972916037399969922 (-46702229825800659/12500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246006695759997550549413782524892426774517359202863654067179893425990154725324894359986859690900819196469979009227020087577075637607204798064710026757085642030382545459851669527982164826960543973464161926813161960082765770834932993451084164268162 (-186932200578626933/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244794810183752859391426102323260694844922238117667061869377679896479366045408849784664079941184118892982395289896099239937635296374383420769034140366092355723439773914626845011735876059323135604286809987807040024952791614701170438146709776892163 (-186862412148436567/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3195747969553391480331274465664849105107009577514344875444354535093616706570354510430987357055617840077370687972442957482815836604639700365609473458446171957202245868856205748027934375316234332173944575092962526087221686664653534767006839549792386 (-184037880112975791/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3195463953813641003975223714252269152835033021265213684808433880514011270359734625407524131866255757727218883471710621038433552632697730700631397227782463414988050073310625891460833337871516241959499275103156390526285440953854190591900943542182018 (-36804305103180801/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3195747969553391480331274465664849105107009577514344875444354535093616706570354510430987357055617840077370687972442957482815831559108606103607473776955193630876484592060331542424547931452379031389079383309829937621513129370169918573881798961467522 (-184037880430492629/50000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244924966699851074079347551269094065028004751618526902054307904786000940845110678700739425841858042033612212970455453152035519646935316080242571909775294758946364622508076803840495697736226639091831163967360983235331409816004198230577628576350470 (-11679368855353239/3125000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245032827042689110003581945373329631181187340346398824903937303406183270332633206071756157887159038737222707470140185813987366092664443639119091667416636688553204503249925923821648642746340166105322296963520985011024501008259984493694037451735303 (-5839878673010517/1562500000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244839975562763015083099514483623765675032350424646086646528102663182959341286019249284826783689018876453842495734449311367387999847796615464795404235754867607848679791696811581778002256299598329844178589310885868725848753537631302773836840829192 (-23358126307270461/6250000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246175531969192346752371330022918102195206801369172645597471471719964345648973707997457190477161799270605735991343899809801362574598015021825352687682130750301108670768615309528864336803976906332703935924840965349424400799957032770872571756937475 (-46735480728724959/12500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3220320931132053596250147864916658877423738732987095428046210476649313358683390596339192754840308233662676875303233335217061988179371426302389510453456142205172923072680467006537606478906600120178549376343748672760391083787329433646453675911311490 (-92726501013837231/25000000000000000:ℚ) true))))

private theorem p481_cap_checked : ∀ j,ClippedCapPowers.Valid (p481_model.capPower j) (p481_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def p481_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤33) (j : Fin n) :
    Fin 33 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p481_supportThrough32 : ∀ j : Fin 32,((p481_model.core.support (p481_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p481_model.core.support (p481_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p481_supportThrough33 : ∀ j : Fin 1,((p481_model.core.support (p481_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 1,((p481_model.core.support (p481_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p481_support_checked : ∀ j,((p481_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p481_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p481_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h33 : j.val<33
  · let offset : Fin 1 := ⟨j.val-32,by omega⟩
    have atIndex : p481_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p481_supportThrough33 offset
    rwa [atIndex] at valid
  omega

private def p481_packedTree0 : ScopedClippedTree 33 10 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243464098506560079053183580166378231125844568078770501719777194801335312502439973718071601857408484090878645443915486941812785747400670378642147750776248729241575784280938108316908449209615624130356908702896028067438920284229519372731294599606402 (-93392888305890927/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243865976610797900040421900835532296621977258581113540632173232149983994028789390958588649623402823594756967898777763969305968121298907308331704450802807483389542621988191577408411675767855574586219951599022819476511508986097501972916037399969922 (-46702229825800659/12500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246006695759997550549413782524892426774517359202863654067179893425990154725324894359986859690900819196469979009227020087577075637607204798064710026757085642030382545459851669527982164826960543973464161926813161960082765770834932993451084164268162 (-186932200578626933/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244794810183752859391426102323260694844922238117667061869377679896479366045408849784664079941184118892982395289896099239937635296374383420769034140366092355723439773914626845011735876059323135604286809987807040024952791614701170438146709776892163 (-186862412148436567/50000000000000000:ℚ) true)))

private theorem p481_packedTree0OK : p481_packedTree0.check p481_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p481_packedTree1 : ScopedClippedTree 33 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3195747969553391480331274465664849105107009577514344875444354535093616706570354510430987357055617840077370687972442957482815836604639700365609473458446171957202245868856205748027934375316234332173944575092962526087221686664653534767006839549792386 (-184037880112975791/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3195463953813641003975223714252269152835033021265213684808433880514011270359734625407524131866255757727218883471710621038433552632697730700631397227782463414988050073310625891460833337871516241959499275103156390526285440953854190591900943542182018 (-36804305103180801/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3195747969553391480331274465664849105107009577514344875444354535093616706570354510430987357055617840077370687972442957482815831559108606103607473776955193630876484592060331542424547931452379031389079383309829937621513129370169918573881798961467522 (-184037880430492629/50000000000000000:ℚ) true)))

private theorem p481_packedTree1OK : p481_packedTree1.check p481_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p481_packedTree2 : ScopedClippedTree 33 10 :=
  .split 0 true p481_packedTree0 p481_packedTree1

private theorem p481_packedTree2OK : p481_packedTree2.check p481_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree0OK,p481_packedTree1OK⟩

private def p481_packedTree3 : ScopedClippedTree 33 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244924966699851074079347551269094065028004751618526902054307904786000940845110678700739425841858042033612212970455453152035519646935316080242571909775294758946364622508076803840495697736226639091831163967360983235331409816004198230577628576350470 (-11679368855353239/3125000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245032827042689110003581945373329631181187340346398824903937303406183270332633206071756157887159038737222707470140185813987366092664443639119091667416636688553204503249925923821648642746340166105322296963520985011024501008259984493694037451735303 (-5839878673010517/1562500000000000:ℚ) true))

private theorem p481_packedTree3OK : p481_packedTree3.check p481_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p481_packedTree4 : ScopedClippedTree 33 10 :=
  .split 1 true p481_packedTree2 p481_packedTree3

private theorem p481_packedTree4OK : p481_packedTree4.check p481_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree2OK,p481_packedTree3OK⟩

private def p481_packedTree5 : ScopedClippedTree 33 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244839975562763015083099514483623765675032350424646086646528102663182959341286019249284826783689018876453842495734449311367387999847796615464795404235754867607848679791696811581778002256299598329844178589310885868725848753537631302773836840829192 (-23358126307270461/6250000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246175531969192346752371330022918102195206801369172645597471471719964345648973707997457190477161799270605735991343899809801362574598015021825352687682130750301108670768615309528864336803976906332703935924840965349424400799957032770872571756937475 (-46735480728724959/12500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3220320931132053596250147864916658877423738732987095428046210476649313358683390596339192754840308233662676875303233335217061988179371426302389510453456142205172923072680467006537606478906600120178549376343748672760391083787329433646453675911311490 (-92726501013837231/25000000000000000:ℚ) true)))

private theorem p481_packedTree5OK : p481_packedTree5.check p481_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p481_packedTree6 : ScopedClippedTree 33 10 :=
  .split 2 true p481_packedTree4 p481_packedTree5

private theorem p481_packedTree6OK : p481_packedTree6.check p481_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree4OK,p481_packedTree5OK⟩

private theorem p481_tree_checked : p481_tree.check p481_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p481_tree=p481_packedTree6 from rfl]
  exact p481_packedTree6OK

private theorem p481_numeric300PositiveNoncyclic309d100To31d10Off12MinTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p481_model.core.parameters p X p481_model.core.orders p481_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p481_model.core.signs i (p481_model.core.orders i 0))
    (bank : p481_tree.BanksSound p481_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p481_model.core.orders p481_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p481_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p481_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p481_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p481_cap_checked,fun j => Fin.elim0 j⟩ ranges p481_tree bank p481_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Off12MinTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p481_model.core.parameters.k:ℝ) (p481_model.core.parameters.A:ℝ)
      (p481_model.core.parameters.d:ℝ) (pairOrbitRow P) p481_model.core.orders p481_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p481_model.core.orders p481_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p481_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p481_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p481_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p481_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p481_model.core.parameters.firstTail:ℝ)+(p481_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p481_model.core.signs i (p481_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p481_numeric300PositiveNoncyclic309d100To31d10Off12MinTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Off12MinCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Off12MinTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p489_supportWords : Array ℕ := #[864746761307534259437158205199712966701306506209630059708292300874594904403017197229335266529171174289282282659478779537192792543846066423982437581927090058184974453459030722399399369016126038711957157393596751182714239126799307611039166960682292363223394222753028071966236338372746227683124675438672665395452384757492366657722428359285238621464470111492349697299660421238119034216016533777228449923323416379243854,
  354089402692548284920785170234328042223517928815662385039594828454317027875163995196950634755283089899084528002937722765563490799546853152105739343019560290758558306920998883019658233530614345404038831869160686838803447132780685928620972038722760561196948377562331180398801606234263592]

private def p489_model : ClippedChartReplay 64 27 8 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p489_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1993226963593/2000000000000:ℚ),(39146820131/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p489_tree : ScopedClippedTree 27 8 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247030522491689138927494254668409088186130204959838228514892829783031501115592122605134922845748481688364343663533039758490998116613061518358753654865281940279134064933745831365656313867184541567420254243434230426603661199269965004973610765971712 (-1869911620867834462659/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203015688534327794905998025910866253092767164592275244473528291009842327992209147118263547215654629932944578731196800474447903866260923667786904380520589625085483681709083566907201954938712105531996084716763273823570302924485230864032568684228736 (-36891284221938993/10000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244310936339535358071379946885585118487165212137913858527877793785951056270178618062149938548422821262981294389924355138626899398111897063159305146807015117748700744083908071362677390295639379663768183655293227297446582637224817801506324945330432 (-116771588719451055123/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202237484365534627513529930297383191606657411775311101354089636096619109904737422026394285156051320663324432121453499663439404798043670387809654274163652452229649121307664634160096243877019299862045853887147507920978141796243681564168169432207488 (-46102901085475279/12500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243089882243446075585888918429556349210154877726782661537669735283496153966851902106472518889098248674190452301695939445269969895485780031726705024795146339191566176800707579075279426546840757383418586987356468992548087367096892114682382014046338 (-93382114722658197/25000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202771602740380513239291116803972953938732468149566380083071998383288833180974371487993238480270819791122852984081412795737558412378375683525553085650861408453233750085398780060713180226036619635210784294905206111648655591822694130661214438039682 (-23055295127432349/6250000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3201790414835355262494994488893613020286794236959347527933226896845811691224969982529653236459748176720894741252938009662733535442180528818156305155309239015688199154598830068889176197876730297962905329205700155492204056181631250815356117876695170 (-92192928011729583/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3201790414835355262494994488893613020286794236959347527933226896845811691224969982529653236459748176720894741252938009662733534972815519646023216818182473232756347464959377570445592583389374745987061355267399071172343797964614077580626329073836162 (-92192927325233907/25000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3242458765096146265281064090088658950617745562415583552226640877275358282108772092470237314774960885833190912160635998673496277319604452971554409890299614796358698817515510291770204754017970614442285877745041787289303346228732402815863240739954949 (-23340985186310746447/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202061276874759596370700691790136423402545454658068341248955215214450525593167665785798690699805439214267144836247409467050535543165020080485270739209671477277890687770106117030761845167861940351816598252826248819839814950679226504181076301205632 (-184401455533454109/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246218587546760568792038249148990229107814641545924919812875629825952307395880840684796597457107108564300843320784262817413049689553851069704673797023721208908706436534350972770831758100337925650969568683939971395925696237408309537937830439420167 (-186944402601544141/50000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243148175275870492298577295951404130774890366585701228999860403717882857148020669027621358910783119371163964415856415928577908939030825631129702657636202364409180917029930648700224524088099122022167936187111382709621610417419420727272941381533826 (-93383789760340493/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219726592251860231022714108899001375406112920738567702739179687241224388099293752635301922481112089363058018174348903365426063044486919298542728394716053176307226927448307046108826739383426197190611915115329228380374889472959578312864671255322754 (-23177346260123013/6250000000000000:ℚ) true))))

private theorem p489_cap_checked : ∀ j,ClippedCapPowers.Valid (p489_model.capPower j) (p489_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem p489_support_checked : ∀ j,((p489_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 27,((p489_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p489_packedTree0 : ScopedClippedTree 27 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247030522491689138927494254668409088186130204959838228514892829783031501115592122605134922845748481688364343663533039758490998116613061518358753654865281940279134064933745831365656313867184541567420254243434230426603661199269965004973610765971712 (-1869911620867834462659/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203015688534327794905998025910866253092767164592275244473528291009842327992209147118263547215654629932944578731196800474447903866260923667786904380520589625085483681709083566907201954938712105531996084716763273823570302924485230864032568684228736 (-36891284221938993/10000000000000000:ℚ) true))

private theorem p489_packedTree0OK : p489_packedTree0.check p489_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p489_packedTree1 : ScopedClippedTree 27 8 :=
  .split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244310936339535358071379946885585118487165212137913858527877793785951056270178618062149938548422821262981294389924355138626899398111897063159305146807015117748700744083908071362677390295639379663768183655293227297446582637224817801506324945330432 (-116771588719451055123/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202237484365534627513529930297383191606657411775311101354089636096619109904737422026394285156051320663324432121453499663439404798043670387809654274163652452229649121307664634160096243877019299862045853887147507920978141796243681564168169432207488 (-46102901085475279/12500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243089882243446075585888918429556349210154877726782661537669735283496153966851902106472518889098248674190452301695939445269969895485780031726705024795146339191566176800707579075279426546840757383418586987356468992548087367096892114682382014046338 (-93382114722658197/25000000000000000:ℚ) true))

private theorem p489_packedTree1OK : p489_packedTree1.check p489_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p489_packedTree2 : ScopedClippedTree 27 8 :=
  .split 1 false p489_packedTree0 p489_packedTree1

private theorem p489_packedTree2OK : p489_packedTree2.check p489_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree0OK,p489_packedTree1OK⟩

private def p489_packedTree3 : ScopedClippedTree 27 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202771602740380513239291116803972953938732468149566380083071998383288833180974371487993238480270819791122852984081412795737558412378375683525553085650861408453233750085398780060713180226036619635210784294905206111648655591822694130661214438039682 (-23055295127432349/6250000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3201790414835355262494994488893613020286794236959347527933226896845811691224969982529653236459748176720894741252938009662733535442180528818156305155309239015688199154598830068889176197876730297962905329205700155492204056181631250815356117876695170 (-92192928011729583/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3201790414835355262494994488893613020286794236959347527933226896845811691224969982529653236459748176720894741252938009662733534972815519646023216818182473232756347464959377570445592583389374745987061355267399071172343797964614077580626329073836162 (-92192927325233907/25000000000000000:ℚ) true)))

private theorem p489_packedTree3OK : p489_packedTree3.check p489_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p489_packedTree4 : ScopedClippedTree 27 8 :=
  .split 0 true p489_packedTree2 p489_packedTree3

private theorem p489_packedTree4OK : p489_packedTree4.check p489_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree2OK,p489_packedTree3OK⟩

private def p489_packedTree5 : ScopedClippedTree 27 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3242458765096146265281064090088658950617745562415583552226640877275358282108772092470237314774960885833190912160635998673496277319604452971554409890299614796358698817515510291770204754017970614442285877745041787289303346228732402815863240739954949 (-23340985186310746447/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202061276874759596370700691790136423402545454658068341248955215214450525593167665785798690699805439214267144836247409467050535543165020080485270739209671477277890687770106117030761845167861940351816598252826248819839814950679226504181076301205632 (-184401455533454109/50000000000000000:ℚ) true))

private theorem p489_packedTree5OK : p489_packedTree5.check p489_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p489_packedTree6 : ScopedClippedTree 27 8 :=
  .split 1 true p489_packedTree4 p489_packedTree5

private theorem p489_packedTree6OK : p489_packedTree6.check p489_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree4OK,p489_packedTree5OK⟩

private def p489_packedTree7 : ScopedClippedTree 27 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3246218587546760568792038249148990229107814641545924919812875629825952307395880840684796597457107108564300843320784262817413049689553851069704673797023721208908706436534350972770831758100337925650969568683939971395925696237408309537937830439420167 (-186944402601544141/50000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3243148175275870492298577295951404130774890366585701228999860403717882857148020669027621358910783119371163964415856415928577908939030825631129702657636202364409180917029930648700224524088099122022167936187111382709621610417419420727272941381533826 (-93383789760340493/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219726592251860231022714108899001375406112920738567702739179687241224388099293752635301922481112089363058018174348903365426063044486919298542728394716053176307226927448307046108826739383426197190611915115329228380374889472959578312864671255322754 (-23177346260123013/6250000000000000:ℚ) true)))

private theorem p489_packedTree7OK : p489_packedTree7.check p489_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p489_packedTree8 : ScopedClippedTree 27 8 :=
  .split 2 true p489_packedTree6 p489_packedTree7

private theorem p489_packedTree8OK : p489_packedTree8.check p489_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree6OK,p489_packedTree7OK⟩

private theorem p489_tree_checked : p489_tree.check p489_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p489_tree=p489_packedTree8 from rfl]
  exact p489_packedTree8OK

private theorem p489_numeric300PositiveNoncyclic309d100To31d10Off21MinTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p489_model.core.parameters p X p489_model.core.orders p489_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p489_model.core.signs i (p489_model.core.orders i 0))
    (bank : p489_tree.BanksSound p489_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p489_model.core.orders p489_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p489_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p489_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p489_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p489_cap_checked,fun j => Fin.elim0 j⟩ ranges p489_tree bank p489_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Off21MinTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p489_model.core.parameters.k:ℝ) (p489_model.core.parameters.A:ℝ)
      (p489_model.core.parameters.d:ℝ) (pairOrbitRow P) p489_model.core.orders p489_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p489_model.core.orders p489_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p489_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p489_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p489_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p489_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p489_model.core.parameters.firstTail:ℝ)+(p489_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p489_model.core.signs i (p489_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p489_numeric300PositiveNoncyclic309d100To31d10Off21MinTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Off21MinCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Off21MinTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p493_supportWords : Array ℕ := #[967219685552628049108973317660027111879646900313816059001895401212127564190358064305656742761741786626289588969557993728726613658184157300165296489996133541241997228123549127085835607134980816044024267294720521116433968115544937796895885175666884937799485877196786290040070146092432228847221439904601810770127155347894318693832256662004278639012003053023307951511029027500367752862540005905848063301805649193188686,
  1000298446502095971467376922979227385657809209642278559176871063567535106573212284594167502043400624456098082082901209547589484131839936616783211819819261786768390857807512193956445043440149687250502039691968395606098029527016747015745260058656456407522374308027815254738959434686360510557166625265194381574813325185779655796837778623157776483427535672418028207240513241516240717062921722093804095548474461056012179,
  1039146549866069891916328975095359574012322798976303560674265719825156358077265224403576081167580928332672271432626277744052846130279386930472873728737977859609813880761700339460770624313102946336239253314032939437342447359369544378443225068484972940901664711145551214114098846259693335238856257818680171438035235397306544239865589786037862446283802549807327519339343700514070609074989100687044034929594179680419677]

private def p493_model : ClippedChartReplay 64 48 8 0 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) p493_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(-14337185537/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9966049718203/10000000000000:ℚ),(9797342503/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(2595405481/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(39146820131/1250000000000:ℚ),(9707670827/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2619544107/625000000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9932494945619/10000000000000:ℚ),(18186035649/312500000000:ℚ),(5233360843/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(809882369/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(809882369/500000000000:ℚ),(809882369/500000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩]]
  bank := ![]

private def p493_tree : ScopedClippedTree 48 8 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250735385917095557254579325188787871587250983043556588421931299093682763187831564152603738295412151721208422644874838331232405617204480625335564647830864882172915422456389651596691155085315430919105663625775037078811555103367513983467791867052162 (-93602259906356307/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248635430215503140609049794239163547158473487580409325592193703825374486201445814980968225439348937488002677852319884219139367583202406993597956604670253467537595458135600737664710430950112707470648386250832140989882091702588563485574795535237248 (-187083582887689413/50000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247764993862698433568638154535647874971436100875885952101562178839599793435961955589017560263496598814519009763013090304164798815459181362891883704311343550580151882457449659991993593531533210545833855749345656565274119631597167875007911255539842 (-187033453032273273/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245470675959160137328313812425695727356822521621556905800315865945052584035950532499168156268615327616419291325571434498973272647998109916234638996972763895970352665443716658410783211666806576700343287191468843158567447890130180738419960107245696 (-186901330104629703/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244838881591645069391417273324363052904592651078317141391721433288201793516389241040377334087342413737876515152456972379504108441178364888566590148599344150996436461271997639684786995151858629530639152605238393895176537810885774352460096622416002 (-93432474088384761/25000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3227211959391396081876367506832006434257797756510734794846334373771361763299737948881653697244407378395334422962794308496215963293001877588649225743561984338074431270547666484013897383298257372804218535196511417425191324845984150938983918602100866 (-3716996788355949933/1000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215363236354275850725385054689648677950406734482368410608146348520873227084179296797296188939599567425658121721068343151724572718901635104824616201702674426933323153881275403823465868005541635068011736591818439437978401450035445140940046483677314 (-185167494091875189/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212728927855454970272498608316253056546975709824345944472901425181700329119611473338631833725157204912076294184920599540062409500633787711953715377499478650459047029125566886002741748942912016441994836139106423701200949913721828996792672732172418 (-1850157876673623/500000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219500322558975701754118517062758126278260967986533369374289882277757056942018065154495317567581675731251452500594721664676459483848975943346329735464250250345236616258868933185059497431192403862988318253309018503530858773205690801279510594420866 (-231757176525056414151/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205409583856526445884097865682181460629659336408122803219449790593936579482247621724872797004225366304282368441677533291913914082253865629615132154482595095272719116287823952215852947920349132191081640355148476952930589716649271176782266594496640 (-23074285058154237/6250000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248473652724711461059060616897708752137420162344776243852002483287723560435111514115907965753852863580299815845171740905809916324391659872502014013604821212953724478674120140783463094172074255113944956588819004710455027291972148473260483243802887 (-58460707897345835289/15625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3240565934592875211780421987653693392264531862149516920202058252244819542528207854751827639993252088990706331563231526711728896849099260849205749647488654617737004427534700672129996248873045827250373267276912095207279289171938624076707739178418306 (-93309437875544871/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3201913278210667503210696099067144501230652608316748993840568043351632905197503855111701994976925306894721555427378473700269941900975011345038456733646923220626246872381080668610136462076597870431977674303465625242166723215725176256166135945490562 (-36878586283510671/10000000000000000:ℚ) true))))

private theorem p493_cap_checked : ∀ j,ClippedCapPowers.Valid (p493_model.capPower j) (p493_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def p493_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤48) (j : Fin n) :
    Fin 48 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p493_supportThrough32 : ∀ j : Fin 32,((p493_model.core.support (p493_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((p493_model.core.support (p493_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p493_supportThrough48 : ∀ j : Fin 16,((p493_model.core.support (p493_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 16,((p493_model.core.support (p493_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p493_support_checked : ∀ j,((p493_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p493_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p493_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h48 : j.val<48
  · let offset : Fin 16 := ⟨j.val-32,by omega⟩
    have atIndex : p493_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p493_supportThrough48 offset
    rwa [atIndex] at valid
  omega

private def p493_packedTree0 : ScopedClippedTree 48 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3250735385917095557254579325188787871587250983043556588421931299093682763187831564152603738295412151721208422644874838331232405617204480625335564647830864882172915422456389651596691155085315430919105663625775037078811555103367513983467791867052162 (-93602259906356307/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248635430215503140609049794239163547158473487580409325592193703825374486201445814980968225439348937488002677852319884219139367583202406993597956604670253467537595458135600737664710430950112707470648386250832140989882091702588563485574795535237248 (-187083582887689413/50000000000000000:ℚ) true))

private theorem p493_packedTree0OK : p493_packedTree0.check p493_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p493_packedTree1 : ScopedClippedTree 48 8 :=
  .split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3247764993862698433568638154535647874971436100875885952101562178839599793435961955589017560263496598814519009763013090304164798815459181362891883704311343550580151882457449659991993593531533210545833855749345656565274119631597167875007911255539842 (-187033453032273273/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3245470675959160137328313812425695727356822521621556905800315865945052584035950532499168156268615327616419291325571434498973272647998109916234638996972763895970352665443716658410783211666806576700343287191468843158567447890130180738419960107245696 (-186901330104629703/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3244838881591645069391417273324363052904592651078317141391721433288201793516389241040377334087342413737876515152456972379504108441178364888566590148599344150996436461271997639684786995151858629530639152605238393895176537810885774352460096622416002 (-93432474088384761/25000000000000000:ℚ) true))

private theorem p493_packedTree1OK : p493_packedTree1.check p493_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p493_packedTree2 : ScopedClippedTree 48 8 :=
  .split 1 false p493_packedTree0 p493_packedTree1

private theorem p493_packedTree2OK : p493_packedTree2.check p493_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree0OK,p493_packedTree1OK⟩

private def p493_packedTree3 : ScopedClippedTree 48 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3227211959391396081876367506832006434257797756510734794846334373771361763299737948881653697244407378395334422962794308496215963293001877588649225743561984338074431270547666484013897383298257372804218535196511417425191324845984150938983918602100866 (-3716996788355949933/1000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215363236354275850725385054689648677950406734482368410608146348520873227084179296797296188939599567425658121721068343151724572718901635104824616201702674426933323153881275403823465868005541635068011736591818439437978401450035445140940046483677314 (-185167494091875189/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212728927855454970272498608316253056546975709824345944472901425181700329119611473338631833725157204912076294184920599540062409500633787711953715377499478650459047029125566886002741748942912016441994836139106423701200949913721828996792672732172418 (-1850157876673623/500000000000000:ℚ) true)))

private theorem p493_packedTree3OK : p493_packedTree3.check p493_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p493_packedTree4 : ScopedClippedTree 48 8 :=
  .split 0 true p493_packedTree2 p493_packedTree3

private theorem p493_packedTree4OK : p493_packedTree4.check p493_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree2OK,p493_packedTree3OK⟩

private def p493_packedTree5 : ScopedClippedTree 48 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3219500322558975701754118517062758126278260967986533369374289882277757056942018065154495317567581675731251452500594721664676459483848975943346329735464250250345236616258868933185059497431192403862988318253309018503530858773205690801279510594420866 (-231757176525056414151/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205409583856526445884097865682181460629659336408122803219449790593936579482247621724872797004225366304282368441677533291913914082253865629615132154482595095272719116287823952215852947920349132191081640355148476952930589716649271176782266594496640 (-23074285058154237/6250000000000000:ℚ) true))

private theorem p493_packedTree5OK : p493_packedTree5.check p493_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p493_packedTree6 : ScopedClippedTree 48 8 :=
  .split 1 true p493_packedTree4 p493_packedTree5

private theorem p493_packedTree6OK : p493_packedTree6.check p493_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree4OK,p493_packedTree5OK⟩

private def p493_packedTree7 : ScopedClippedTree 48 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3248473652724711461059060616897708752137420162344776243852002483287723560435111514115907965753852863580299815845171740905809916324391659872502014013604821212953724478674120140783463094172074255113944956588819004710455027291972148473260483243802887 (-58460707897345835289/15625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3240565934592875211780421987653693392264531862149516920202058252244819542528207854751827639993252088990706331563231526711728896849099260849205749647488654617737004427534700672129996248873045827250373267276912095207279289171938624076707739178418306 (-93309437875544871/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3201913278210667503210696099067144501230652608316748993840568043351632905197503855111701994976925306894721555427378473700269941900975011345038456733646923220626246872381080668610136462076597870431977674303465625242166723215725176256166135945490562 (-36878586283510671/10000000000000000:ℚ) true)))

private theorem p493_packedTree7OK : p493_packedTree7.check p493_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def p493_packedTree8 : ScopedClippedTree 48 8 :=
  .split 2 true p493_packedTree6 p493_packedTree7

private theorem p493_packedTree8OK : p493_packedTree8.check p493_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree6OK,p493_packedTree7OK⟩

private theorem p493_tree_checked : p493_tree.check p493_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p493_tree=p493_packedTree8 from rfl]
  exact p493_packedTree8OK

private theorem p493_numeric300PositiveNoncyclic309d100To31d10Diag2MinTaigeckgckaeiGrouped4Support16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p493_model.core.parameters p X p493_model.core.orders p493_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p493_model.core.signs i (p493_model.core.orders i 0))
    (bank : p493_tree.BanksSound p493_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p493_model.core.orders p493_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p493_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,p493_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p493_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p493_cap_checked,fun j => Fin.elim0 j⟩ ranges p493_tree bank p493_tree_checked

theorem exclude300PositiveNoncyclic309d100To31d10Diag2MinTaigeckgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (p493_model.core.parameters.k:ℝ) (p493_model.core.parameters.A:ℝ)
      (p493_model.core.parameters.d:ℝ) (pairOrbitRow P) p493_model.core.orders p493_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p493_model.core.orders p493_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p493_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p493_model.core.parameters.k := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p493_model.core.parameters.d := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p493_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p493_model.core.parameters.firstTail:ℝ)+(p493_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (10/21 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/209 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p493_model.core.signs i (p493_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p493_numeric300PositiveNoncyclic309d100To31d10Diag2MinTaigeckgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic309d100To31d10Diag2MinCoverTaigeckgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic309d100To31d10Diag2MinTaigeckgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ)
      (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(21406750000000000000000/24866506512776559747831:ℚ), (5621/6242:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/62777:ℚ), (2500/3121:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (confined : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) :
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
  have bdiag0_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Diag0MaxCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff01_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Off01MaxCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff02_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Off02MinCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff10_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Off10MaxCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag1_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Diag1MinCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag1_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 1+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Diag1MaxCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff12_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Off12MinCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff21_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Off21MinCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag2_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic309d100To31d10Diag2MinCoverTaigeckgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  exact ⟨bdiag0_max, boff01_max, boff02_min, boff10_max, bdiag1_min, bdiag1_max, boff12_min, boff21_min, bdiag2_min⟩

#print axioms solution
