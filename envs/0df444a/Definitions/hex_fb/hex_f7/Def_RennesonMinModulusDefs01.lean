-- Prove2me | Definitions.hex_fb.hex_f7.Def_RennesonMinModulusDefs01
-- name    : RennesonMinModulusDefs01
-- status  : Definition
-- author  : @jarfo
-- created : 2026-12-14T18:18:56.28589+00:00
-- url     : https://prove2.me/theorems/fbf7382d-477a-5045-ac1f-3d249959a6a2
-- title:
--   Definitions for Renneson's minimum-modulus proof, part 1
-- statement:
--   Definitions used by the Prove2Me port of R. Renneson's Lean proof that the least modulus $M$ admitting a valid $n$-element subset of $\mathbb Z/M\mathbb Z$ is $2^n-2^{\lfloor\log_2 n\rfloor}$ (hexagon:2612.01482v1). Every name lives in the namespace `Renneson`, and this file also registers the project namespaces. A finite set $A$ of residues is *valid* (`Valid`) when the only $|A|$-element multiset drawn from $A$ with the same sum as $A$ is $A$ itself. A *board* (`Board`) is a valid set on which $x\mapsto 2x$ is injective.
--
--   Part 1 contains:
--   - the framework of sparse linear systems: columns, blocks, systems, the feasibility predicate on the unit box, and the variable and row index types `Var` and `Row` of Section 9;
--   - the basic notions: validity, boards, signed subset relations, rankings and fixed-displacement rows (Sections 2 and 4);
--   - the complementary-cut words, graphs, moments and polynomial sign certificates (Section 8);
--   - full exchanges, arrows and pair classes (Sections 5 to 7), together with projection, affine and payment notions of the reduction (Sections 2 and 3) and the center rules and measures (Section 5).
--
--   The definitions are copied verbatim from the source, commit e6ccf3c, apart from the namespace wrapper.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Renneson

section -- namespaces
namespace Fonollosa end Fonollosa
namespace FormalCenters end FormalCenters
namespace FormalCenters.Anchor end FormalCenters.Anchor
namespace FormalCenters.Branches end FormalCenters.Branches
namespace FormalCenters.Capacity end FormalCenters.Capacity
namespace FormalCenters.CenterCosts end FormalCenters.CenterCosts
namespace FormalCenters.NoFour end FormalCenters.NoFour
namespace FormalCenters.Rule end FormalCenters.Rule
namespace FormalCenters.Short end FormalCenters.Short
namespace FormalCenters.Three end FormalCenters.Three
namespace FormalCenters.ends end FormalCenters.ends
namespace FormalCenters.exterior end FormalCenters.exterior
namespace FormalCenters.isolated end FormalCenters.isolated
namespace FormalCenters.measure end FormalCenters.measure
namespace FormalCenters.mids end FormalCenters.mids
namespace FormalCenters.otherFour end FormalCenters.otherFour
namespace FormalCenters.outputs end FormalCenters.outputs
namespace FormalCenters.prescribed end FormalCenters.prescribed
namespace FormalCenters.shift end FormalCenters.shift
namespace FormalCenters.tips end FormalCenters.tips
namespace FormalCenters.wt end FormalCenters.wt
namespace FormalCuts end FormalCuts
namespace FormalCuts.Exterior end FormalCuts.Exterior
namespace FormalCuts.Four end FormalCuts.Four
namespace FormalCuts.Four.Tree end FormalCuts.Four.Tree
namespace FormalCuts.Four.Tree.brecOn end FormalCuts.Four.Tree.brecOn
namespace FormalCuts.Four.Tree.cut0 end FormalCuts.Four.Tree.cut0
namespace FormalCuts.Four.Tree.cut1 end FormalCuts.Four.Tree.cut1
namespace FormalCuts.Four.Tree.cut2 end FormalCuts.Four.Tree.cut2
namespace FormalCuts.Four.Tree.cut3 end FormalCuts.Four.Tree.cut3
namespace FormalCuts.Four.Tree.leaf end FormalCuts.Four.Tree.leaf
namespace FormalCuts.Four.poly000 end FormalCuts.Four.poly000
namespace FormalCuts.Four.poly001 end FormalCuts.Four.poly001
namespace FormalCuts.Four.poly002 end FormalCuts.Four.poly002
namespace FormalCuts.Four.poly003 end FormalCuts.Four.poly003
namespace FormalCuts.Four.poly010 end FormalCuts.Four.poly010
namespace FormalCuts.Four.poly011 end FormalCuts.Four.poly011
namespace FormalCuts.Four.poly012 end FormalCuts.Four.poly012
namespace FormalCuts.Four.poly013 end FormalCuts.Four.poly013
namespace FormalCuts.Four.poly020 end FormalCuts.Four.poly020
namespace FormalCuts.Four.poly021 end FormalCuts.Four.poly021
namespace FormalCuts.Four.poly022 end FormalCuts.Four.poly022
namespace FormalCuts.Four.poly023 end FormalCuts.Four.poly023
namespace FormalCuts.Four.poly030 end FormalCuts.Four.poly030
namespace FormalCuts.Four.poly031 end FormalCuts.Four.poly031
namespace FormalCuts.Four.poly032 end FormalCuts.Four.poly032
namespace FormalCuts.Four.poly033 end FormalCuts.Four.poly033
namespace FormalCuts.Four.poly040 end FormalCuts.Four.poly040
namespace FormalCuts.Four.poly041 end FormalCuts.Four.poly041
namespace FormalCuts.Four.poly042 end FormalCuts.Four.poly042
namespace FormalCuts.Four.poly043 end FormalCuts.Four.poly043
namespace FormalCuts.Four.poly100 end FormalCuts.Four.poly100
namespace FormalCuts.Four.poly101 end FormalCuts.Four.poly101
namespace FormalCuts.Four.poly102 end FormalCuts.Four.poly102
namespace FormalCuts.Four.poly103 end FormalCuts.Four.poly103
namespace FormalCuts.Four.poly110 end FormalCuts.Four.poly110
namespace FormalCuts.Four.poly111 end FormalCuts.Four.poly111
namespace FormalCuts.Four.poly112 end FormalCuts.Four.poly112
namespace FormalCuts.Four.poly113 end FormalCuts.Four.poly113
namespace FormalCuts.Four.poly120 end FormalCuts.Four.poly120
namespace FormalCuts.Four.poly121 end FormalCuts.Four.poly121
namespace FormalCuts.Four.poly122 end FormalCuts.Four.poly122
namespace FormalCuts.Four.poly123 end FormalCuts.Four.poly123
namespace FormalCuts.Four.poly130 end FormalCuts.Four.poly130
namespace FormalCuts.Four.poly131 end FormalCuts.Four.poly131
namespace FormalCuts.Four.poly132 end FormalCuts.Four.poly132
namespace FormalCuts.Four.poly133 end FormalCuts.Four.poly133
namespace FormalCuts.Four.poly140 end FormalCuts.Four.poly140
namespace FormalCuts.Four.poly141 end FormalCuts.Four.poly141
namespace FormalCuts.Four.poly142 end FormalCuts.Four.poly142
namespace FormalCuts.Four.poly143 end FormalCuts.Four.poly143
namespace FormalCuts.Four.poly200 end FormalCuts.Four.poly200
namespace FormalCuts.Four.poly201 end FormalCuts.Four.poly201
namespace FormalCuts.Four.poly202 end FormalCuts.Four.poly202
namespace FormalCuts.Four.poly203 end FormalCuts.Four.poly203
namespace FormalCuts.Four.poly210 end FormalCuts.Four.poly210
namespace FormalCuts.Four.poly211 end FormalCuts.Four.poly211
namespace FormalCuts.Four.poly212 end FormalCuts.Four.poly212
namespace FormalCuts.Four.poly213 end FormalCuts.Four.poly213
namespace FormalCuts.Four.poly220 end FormalCuts.Four.poly220
namespace FormalCuts.Four.poly221 end FormalCuts.Four.poly221
namespace FormalCuts.Four.poly222 end FormalCuts.Four.poly222
namespace FormalCuts.Four.poly223 end FormalCuts.Four.poly223
namespace FormalCuts.Four.poly230 end FormalCuts.Four.poly230
namespace FormalCuts.Four.poly231 end FormalCuts.Four.poly231
namespace FormalCuts.Four.poly232 end FormalCuts.Four.poly232
namespace FormalCuts.Four.poly233 end FormalCuts.Four.poly233
namespace FormalCuts.Four.poly240 end FormalCuts.Four.poly240
namespace FormalCuts.Four.poly241 end FormalCuts.Four.poly241
namespace FormalCuts.Four.poly242 end FormalCuts.Four.poly242
namespace FormalCuts.Four.poly243 end FormalCuts.Four.poly243
namespace FormalCuts.Four.poly300 end FormalCuts.Four.poly300
namespace FormalCuts.Four.poly301 end FormalCuts.Four.poly301
namespace FormalCuts.Four.poly302 end FormalCuts.Four.poly302
namespace FormalCuts.Four.poly303 end FormalCuts.Four.poly303
namespace FormalCuts.Four.poly310 end FormalCuts.Four.poly310
namespace FormalCuts.Four.poly311 end FormalCuts.Four.poly311
namespace FormalCuts.Four.poly312 end FormalCuts.Four.poly312
namespace FormalCuts.Four.poly313 end FormalCuts.Four.poly313
namespace FormalCuts.Four.poly320 end FormalCuts.Four.poly320
namespace FormalCuts.Four.poly321 end FormalCuts.Four.poly321
namespace FormalCuts.Four.poly322 end FormalCuts.Four.poly322
namespace FormalCuts.Four.poly323 end FormalCuts.Four.poly323
namespace FormalCuts.Four.poly330 end FormalCuts.Four.poly330
namespace FormalCuts.Four.poly331 end FormalCuts.Four.poly331
namespace FormalCuts.Four.poly332 end FormalCuts.Four.poly332
namespace FormalCuts.Four.poly333 end FormalCuts.Four.poly333
namespace FormalCuts.Four.poly340 end FormalCuts.Four.poly340
namespace FormalCuts.Four.poly341 end FormalCuts.Four.poly341
namespace FormalCuts.Four.poly342 end FormalCuts.Four.poly342
namespace FormalCuts.Four.poly343 end FormalCuts.Four.poly343
namespace FormalCuts.Four.poly400 end FormalCuts.Four.poly400
namespace FormalCuts.Four.poly401 end FormalCuts.Four.poly401
namespace FormalCuts.Four.poly402 end FormalCuts.Four.poly402
namespace FormalCuts.Four.poly403 end FormalCuts.Four.poly403
namespace FormalCuts.Four.poly410 end FormalCuts.Four.poly410
namespace FormalCuts.Four.poly411 end FormalCuts.Four.poly411
namespace FormalCuts.Four.poly412 end FormalCuts.Four.poly412
namespace FormalCuts.Four.poly413 end FormalCuts.Four.poly413
namespace FormalCuts.Four.poly420 end FormalCuts.Four.poly420
namespace FormalCuts.Four.poly421 end FormalCuts.Four.poly421
namespace FormalCuts.Four.poly422 end FormalCuts.Four.poly422
namespace FormalCuts.Four.poly423 end FormalCuts.Four.poly423
namespace FormalCuts.Four.poly430 end FormalCuts.Four.poly430
namespace FormalCuts.Four.poly431 end FormalCuts.Four.poly431
namespace FormalCuts.Four.poly432 end FormalCuts.Four.poly432
namespace FormalCuts.Four.poly433 end FormalCuts.Four.poly433
namespace FormalCuts.Four.poly440 end FormalCuts.Four.poly440
namespace FormalCuts.Four.poly441 end FormalCuts.Four.poly441
namespace FormalCuts.Four.poly442 end FormalCuts.Four.poly442
namespace FormalCuts.Four.poly443 end FormalCuts.Four.poly443
namespace FormalCuts.Four.poly500 end FormalCuts.Four.poly500
namespace FormalCuts.Four.poly501 end FormalCuts.Four.poly501
namespace FormalCuts.Four.poly502 end FormalCuts.Four.poly502
namespace FormalCuts.Four.poly503 end FormalCuts.Four.poly503
namespace FormalCuts.Four.poly510 end FormalCuts.Four.poly510
namespace FormalCuts.Four.poly511 end FormalCuts.Four.poly511
namespace FormalCuts.Four.poly512 end FormalCuts.Four.poly512
namespace FormalCuts.Four.poly513 end FormalCuts.Four.poly513
namespace FormalCuts.Four.poly520 end FormalCuts.Four.poly520
namespace FormalCuts.Four.poly521 end FormalCuts.Four.poly521
namespace FormalCuts.Four.poly522 end FormalCuts.Four.poly522
namespace FormalCuts.Four.poly523 end FormalCuts.Four.poly523
namespace FormalCuts.Four.poly530 end FormalCuts.Four.poly530
namespace FormalCuts.Four.poly531 end FormalCuts.Four.poly531
namespace FormalCuts.Four.poly532 end FormalCuts.Four.poly532
namespace FormalCuts.Four.poly533 end FormalCuts.Four.poly533
namespace FormalCuts.Four.poly540 end FormalCuts.Four.poly540
namespace FormalCuts.Four.poly541 end FormalCuts.Four.poly541
namespace FormalCuts.Four.poly542 end FormalCuts.Four.poly542
namespace FormalCuts.Four.poly543 end FormalCuts.Four.poly543
namespace FormalCuts.Four.verify end FormalCuts.Four.verify
namespace FormalCuts.ProperRow end FormalCuts.ProperRow
namespace FormalCuts.Supported end FormalCuts.Supported
namespace FormalCuts.Two end FormalCuts.Two
namespace FormalCuts.Two.Tree end FormalCuts.Two.Tree
namespace FormalCuts.Two.Tree.brecOn end FormalCuts.Two.Tree.brecOn
namespace FormalCuts.Two.Tree.cut0 end FormalCuts.Two.Tree.cut0
namespace FormalCuts.Two.Tree.cut1 end FormalCuts.Two.Tree.cut1
namespace FormalCuts.Two.Tree.leaf end FormalCuts.Two.Tree.leaf
namespace FormalCuts.Two.poly0 end FormalCuts.Two.poly0
namespace FormalCuts.Two.poly1 end FormalCuts.Two.poly1
namespace FormalCuts.Two.poly2 end FormalCuts.Two.poly2
namespace FormalCuts.Two.poly3 end FormalCuts.Two.poly3
namespace FormalCuts.Two.poly4 end FormalCuts.Two.poly4
namespace FormalCuts.Two.poly5 end FormalCuts.Two.poly5
namespace FormalCuts.Two.poly6 end FormalCuts.Two.poly6
namespace FormalCuts.Two.verify end FormalCuts.Two.verify
namespace FormalCuts.charge end FormalCuts.charge
namespace FormalCuts.check3 end FormalCuts.check3
namespace FormalCuts.check4 end FormalCuts.check4
namespace FormalCuts.check5 end FormalCuts.check5
namespace FormalCuts.check6 end FormalCuts.check6
namespace FormalCuts.corr end FormalCuts.corr
namespace FormalCuts.cylinder end FormalCuts.cylinder
namespace FormalCuts.dblStamp end FormalCuts.dblStamp
namespace FormalCuts.diff end FormalCuts.diff
namespace FormalCuts.edge end FormalCuts.edge
namespace FormalCuts.ev3 end FormalCuts.ev3
namespace FormalCuts.ev4 end FormalCuts.ev4
namespace FormalCuts.ev5 end FormalCuts.ev5
namespace FormalCuts.ev6 end FormalCuts.ev6
namespace FormalCuts.half3 end FormalCuts.half3
namespace FormalCuts.half4 end FormalCuts.half4
namespace FormalCuts.half5 end FormalCuts.half5
namespace FormalCuts.half6 end FormalCuts.half6
namespace FormalCuts.helpCount end FormalCuts.helpCount
namespace FormalCuts.incidences end FormalCuts.incidences
namespace FormalCuts.leftDeg end FormalCuts.leftDeg
namespace FormalCuts.lift3 end FormalCuts.lift3
namespace FormalCuts.lift4 end FormalCuts.lift4
namespace FormalCuts.lift5 end FormalCuts.lift5
namespace FormalCuts.lift6 end FormalCuts.lift6
namespace FormalCuts.marks end FormalCuts.marks
namespace FormalCuts.matchWeight end FormalCuts.matchWeight
namespace FormalCuts.nonedgeCost end FormalCuts.nonedgeCost
namespace FormalCuts.onPair end FormalCuts.onPair
namespace FormalCuts.overPairs end FormalCuts.overPairs
namespace FormalCuts.properMass end FormalCuts.properMass
namespace FormalCuts.rightDeg end FormalCuts.rightDeg
namespace FormalCuts.rowBound end FormalCuts.rowBound
namespace FormalCuts.slack end FormalCuts.slack
namespace FormalCuts.slope end FormalCuts.slope
namespace FormalCuts.stamp end FormalCuts.stamp
namespace FormalCuts.step end FormalCuts.step
namespace FormalCuts.strippedPrice end FormalCuts.strippedPrice
namespace FormalCuts.sumCuts end FormalCuts.sumCuts
namespace FormalCuts.term end FormalCuts.term
namespace FormalCuts.total end FormalCuts.total
namespace FormalCuts.unusedStamps end FormalCuts.unusedStamps
namespace FormalCuts.wordVal end FormalCuts.wordVal
namespace FormalDomains end FormalDomains
namespace FormalDomains.Active end FormalDomains.Active
namespace FormalDomains.Active.selfRows end FormalDomains.Active.selfRows
namespace FormalDomains.Frame end FormalDomains.Frame
namespace FormalDomains.Gain end FormalDomains.Gain
namespace FormalDomains.H end FormalDomains.H
namespace FormalDomains.J end FormalDomains.J
namespace FormalDomains.Joint end FormalDomains.Joint
namespace FormalDomains.Joint.Common end FormalDomains.Joint.Common
namespace FormalDomains.Joint.Pay end FormalDomains.Joint.Pay
namespace FormalDomains.Joint.Retained end FormalDomains.Joint.Retained
namespace FormalDomains.Joint.Sent end FormalDomains.Joint.Sent
namespace FormalDomains.Joint.Sent.pick end FormalDomains.Joint.Sent.pick
namespace FormalDomains.Joint.Spend end FormalDomains.Joint.Spend
namespace FormalDomains.Joint.accept end FormalDomains.Joint.accept
namespace FormalDomains.Joint.cells end FormalDomains.Joint.cells
namespace FormalDomains.Joint.count end FormalDomains.Joint.count
namespace FormalDomains.Joint.good end FormalDomains.Joint.good
namespace FormalDomains.Joint.kept end FormalDomains.Joint.kept
namespace FormalDomains.Joint.qualify end FormalDomains.Joint.qualify
namespace FormalDomains.K end FormalDomains.K
namespace FormalDomains.Masks end FormalDomains.Masks
namespace FormalDomains.Masks.fibers end FormalDomains.Masks.fibers
namespace FormalDomains.Masks.half_extra end FormalDomains.Masks.half_extra
namespace FormalDomains.Masks.mk end FormalDomains.Masks.mk
namespace FormalDomains.Masks.signs end FormalDomains.Masks.signs
namespace FormalDomains.Mixed end FormalDomains.Mixed
namespace FormalDomains.Pair end FormalDomains.Pair
namespace FormalDomains.Pair.crossRows end FormalDomains.Pair.crossRows
namespace FormalDomains.bothSides end FormalDomains.bothSides
namespace FormalDomains.cube end FormalDomains.cube
namespace FormalDomains.density end FormalDomains.density
namespace FormalDomains.direct end FormalDomains.direct
namespace FormalDomains.dualRead end FormalDomains.dualRead
namespace FormalDomains.exterior end FormalDomains.exterior
namespace FormalDomains.massSum end FormalDomains.massSum
namespace FormalDomains.neg end FormalDomains.neg
namespace FormalDomains.padded end FormalDomains.padded
namespace FormalDomains.point end FormalDomains.point
namespace FormalDomains.pos end FormalDomains.pos
namespace FormalDomains.read end FormalDomains.read
namespace FormalDomains.reflSet end FormalDomains.reflSet
namespace FormalDomains.reflect end FormalDomains.reflect
namespace FormalDomains.sig end FormalDomains.sig
namespace FormalDomains.source end FormalDomains.source
namespace FormalDomains.tail end FormalDomains.tail
namespace FormalDomains.triple end FormalDomains.triple
namespace FormalDomains.unitTag end FormalDomains.unitTag
namespace FormalExchange end FormalExchange
namespace FormalExchange.Kin end FormalExchange.Kin
namespace FormalExchange.Residual end FormalExchange.Residual
namespace FormalExchange.Sharp end FormalExchange.Sharp
namespace FormalExchange.active end FormalExchange.active
namespace FormalExchange.classAvg end FormalExchange.classAvg
namespace FormalExchange.classMass end FormalExchange.classMass
namespace FormalExchange.classP end FormalExchange.classP
namespace FormalExchange.classPairs end FormalExchange.classPairs
namespace FormalExchange.classTag end FormalExchange.classTag
namespace FormalExchange.contributing end FormalExchange.contributing
namespace FormalExchange.eligible end FormalExchange.eligible
namespace FormalExchange.helpTag end FormalExchange.helpTag
namespace FormalExchange.higher end FormalExchange.higher
namespace FormalExchange.marked end FormalExchange.marked
namespace FormalExchange.ordered end FormalExchange.ordered
namespace FormalExchange.otherInputs end FormalExchange.otherInputs
namespace FormalExchange.others end FormalExchange.others
namespace FormalExchange.profile end FormalExchange.profile
namespace FormalExchange.properHigh end FormalExchange.properHigh
namespace FormalExchange.rMass end FormalExchange.rMass
namespace FormalExchange.rankRows end FormalExchange.rankRows
namespace FormalExchange.remNeg end FormalExchange.remNeg
namespace FormalExchange.remPos end FormalExchange.remPos
namespace FormalExchange.rowWeight end FormalExchange.rowWeight
namespace FormalExchange.step end FormalExchange.step
namespace FormalExchange.triFreq end FormalExchange.triFreq
namespace FormalLayers end FormalLayers
namespace FormalLayers.Block end FormalLayers.Block
namespace FormalLayers.Block.lower end FormalLayers.Block.lower
namespace FormalLayers.Block.run end FormalLayers.Block.run
namespace FormalLayers.Block.scalar end FormalLayers.Block.scalar
namespace FormalLayers.Block.value end FormalLayers.Block.value
namespace FormalLayers.ExchangeProfile end FormalLayers.ExchangeProfile
namespace FormalLayers.FullRow end FormalLayers.FullRow
namespace FormalLayers.GraphAt end FormalLayers.GraphAt
namespace FormalLayers.H6 end FormalLayers.H6
namespace FormalLayers.I4' end FormalLayers.I4'
namespace FormalLayers.I5 end FormalLayers.I5
namespace FormalLayers.I6 end FormalLayers.I6
namespace FormalLayers.LengthProfile end FormalLayers.LengthProfile
namespace FormalLayers.Limit end FormalLayers.Limit
namespace FormalLayers.Limit.endpoint end FormalLayers.Limit.endpoint
namespace FormalLayers.Limit.joint end FormalLayers.Limit.joint
namespace FormalLayers.Limit.mass end FormalLayers.Limit.mass
namespace FormalLayers.Limit.number end FormalLayers.Limit.number
namespace FormalLayers.Limit.proper end FormalLayers.Limit.proper
namespace FormalLayers.Limit.properSep end FormalLayers.Limit.properSep
namespace FormalLayers.Limit.separation end FormalLayers.Limit.separation
namespace FormalLayers.Limit.slope end FormalLayers.Limit.slope
namespace FormalLayers.Limit.threes end FormalLayers.Limit.threes
namespace FormalLayers.Limit.twos end FormalLayers.Limit.twos
namespace FormalLayers.Meets end FormalLayers.Meets
namespace FormalLayers.N end FormalLayers.N
namespace FormalLayers.Row end FormalLayers.Row
namespace FormalLayers.Row.cap end FormalLayers.Row.cap
namespace FormalLayers.Row.complement end FormalLayers.Row.complement
namespace FormalLayers.Row.deletion end FormalLayers.Row.deletion
namespace FormalLayers.Row.domain end FormalLayers.Row.domain
namespace FormalLayers.Row.eqn end FormalLayers.Row.eqn
namespace FormalLayers.Row.excludeFive end FormalLayers.Row.excludeFive
namespace FormalLayers.Row.five end FormalLayers.Row.five
namespace FormalLayers.Row.four end FormalLayers.Row.four
namespace FormalLayers.Row.growth end FormalLayers.Row.growth
namespace FormalLayers.Row.helpers end FormalLayers.Row.helpers
namespace FormalLayers.Row.isolated end FormalLayers.Row.isolated
namespace FormalLayers.Row.last end FormalLayers.Row.last
namespace FormalLayers.Row.middle end FormalLayers.Row.middle
namespace FormalLayers.Row.moment end FormalLayers.Row.moment
namespace FormalLayers.Row.noneSix end FormalLayers.Row.noneSix
namespace FormalLayers.Row.oneSix end FormalLayers.Row.oneSix
namespace FormalLayers.Row.opposite end FormalLayers.Row.opposite
namespace FormalLayers.Row.orderThree end FormalLayers.Row.orderThree
namespace FormalLayers.Row.pathMax end FormalLayers.Row.pathMax
namespace FormalLayers.Row.pathMin end FormalLayers.Row.pathMin
namespace FormalLayers.Row.plain end FormalLayers.Row.plain
namespace FormalLayers.Row.rank end FormalLayers.Row.rank
namespace FormalLayers.Row.siblings end FormalLayers.Row.siblings
namespace FormalLayers.Row.six end FormalLayers.Row.six
namespace FormalLayers.Row.slot end FormalLayers.Row.slot
namespace FormalLayers.Row.small end FormalLayers.Row.small
namespace FormalLayers.Row.support end FormalLayers.Row.support
namespace FormalLayers.Row.tail10a end FormalLayers.Row.tail10a
namespace FormalLayers.Row.tail10b end FormalLayers.Row.tail10b
namespace FormalLayers.Row.tail10c end FormalLayers.Row.tail10c
namespace FormalLayers.Row.tail12 end FormalLayers.Row.tail12
namespace FormalLayers.Row.tail7x end FormalLayers.Row.tail7x
namespace FormalLayers.Row.tail7y end FormalLayers.Row.tail7y
namespace FormalLayers.Row.three end FormalLayers.Row.three
namespace FormalLayers.Row.together end FormalLayers.Row.together
namespace FormalLayers.Row.total end FormalLayers.Row.total
namespace FormalLayers.Row.triangle end FormalLayers.Row.triangle
namespace FormalLayers.Row.triple end FormalLayers.Row.triple
namespace FormalLayers.Row.uses end FormalLayers.Row.uses
namespace FormalLayers.Row.vacant end FormalLayers.Row.vacant
namespace FormalLayers.Supported end FormalLayers.Supported
namespace FormalLayers.System end FormalLayers.System
namespace FormalLayers.System.mk end FormalLayers.System.mk
namespace FormalLayers.TailCenters end FormalLayers.TailCenters
namespace FormalLayers.TailProfile end FormalLayers.TailProfile
namespace FormalLayers.Term end FormalLayers.Term
namespace FormalLayers.Term.mk end FormalLayers.Term.mk
namespace FormalLayers.Var end FormalLayers.Var
namespace FormalLayers.Var.U end FormalLayers.Var.U
namespace FormalLayers.Var.Z end FormalLayers.Var.Z
namespace FormalLayers.Var.exchange end FormalLayers.Var.exchange
namespace FormalLayers.Var.mass end FormalLayers.Var.mass
namespace FormalLayers.Var.p end FormalLayers.Var.p
namespace FormalLayers.Var.q end FormalLayers.Var.q
namespace FormalLayers.Var.tri end FormalLayers.Var.tri
namespace FormalLayers.Var.vacancy end FormalLayers.Var.vacancy
namespace FormalLayers.above end FormalLayers.above
namespace FormalLayers.afterCut end FormalLayers.afterCut
namespace FormalLayers.arranged end FormalLayers.arranged
namespace FormalLayers.blockSum end FormalLayers.blockSum
namespace FormalLayers.blockVal end FormalLayers.blockVal
namespace FormalLayers.bucket end FormalLayers.bucket
namespace FormalLayers.bucketSum end FormalLayers.bucketSum
namespace FormalLayers.capMass end FormalLayers.capMass
namespace FormalLayers.caps_le end FormalLayers.caps_le
namespace FormalLayers.centerRows end FormalLayers.centerRows
namespace FormalLayers.classCap end FormalLayers.classCap
namespace FormalLayers.classLimits end FormalLayers.classLimits
namespace FormalLayers.classes end FormalLayers.classes
namespace FormalLayers.commonSums end FormalLayers.commonSums
namespace FormalLayers.constants end FormalLayers.constants
namespace FormalLayers.countAt end FormalLayers.countAt
namespace FormalLayers.cutHalf end FormalLayers.cutHalf
namespace FormalLayers.cutIncome end FormalLayers.cutIncome
namespace FormalLayers.cutSum end FormalLayers.cutSum
namespace FormalLayers.cuts end FormalLayers.cuts
namespace FormalLayers.deletedCount end FormalLayers.deletedCount
namespace FormalLayers.domainMass end FormalLayers.domainMass
namespace FormalLayers.e end FormalLayers.e
namespace FormalLayers.edgeChoices end FormalLayers.edgeChoices
namespace FormalLayers.edgeCoeff end FormalLayers.edgeCoeff
namespace FormalLayers.edgeCount end FormalLayers.edgeCount
namespace FormalLayers.edgeDue end FormalLayers.edgeDue
namespace FormalLayers.edgeFreq end FormalLayers.edgeFreq
namespace FormalLayers.edgeTerms end FormalLayers.edgeTerms
namespace FormalLayers.edgeWeight end FormalLayers.edgeWeight
namespace FormalLayers.endingMass end FormalLayers.endingMass
namespace FormalLayers.evalCol end FormalLayers.evalCol
namespace FormalLayers.exchangeBlocks end FormalLayers.exchangeBlocks
namespace FormalLayers.exchangeMass end FormalLayers.exchangeMass
namespace FormalLayers.exchangeMoment end FormalLayers.exchangeMoment
namespace FormalLayers.exchangeTerms end FormalLayers.exchangeTerms
namespace FormalLayers.fetch end FormalLayers.fetch
namespace FormalLayers.firstHalf end FormalLayers.firstHalf
namespace FormalLayers.floorCol end FormalLayers.floorCol
namespace FormalLayers.floorTerm end FormalLayers.floorTerm
namespace FormalLayers.frac end FormalLayers.frac
namespace FormalLayers.freqZ end FormalLayers.freqZ
namespace FormalLayers.fullAt end FormalLayers.fullAt
namespace FormalLayers.fullCount end FormalLayers.fullCount
namespace FormalLayers.fullRank end FormalLayers.fullRank
namespace FormalLayers.gate end FormalLayers.gate
namespace FormalLayers.helperLimit end FormalLayers.helperLimit
namespace FormalLayers.higherClasses end FormalLayers.higherClasses
namespace FormalLayers.higherMass end FormalLayers.higherMass
namespace FormalLayers.higherRanks end FormalLayers.higherRanks
namespace FormalLayers.hitSum end FormalLayers.hitSum
namespace FormalLayers.inc4 end FormalLayers.inc4
namespace FormalLayers.inc5 end FormalLayers.inc5
namespace FormalLayers.inc6 end FormalLayers.inc6
namespace FormalLayers.incidences end FormalLayers.incidences
namespace FormalLayers.inner end FormalLayers.inner
namespace FormalLayers.instReprLimit end FormalLayers.instReprLimit
namespace FormalLayers.instReprLimit.repr end FormalLayers.instReprLimit.repr
namespace FormalLayers.instReprRow end FormalLayers.instReprRow
namespace FormalLayers.instReprRow.repr end FormalLayers.instReprRow.repr
namespace FormalLayers.instReprVar end FormalLayers.instReprVar
namespace FormalLayers.instReprVar.repr end FormalLayers.instReprVar.repr
namespace FormalLayers.labelType end FormalLayers.labelType
namespace FormalLayers.labels end FormalLayers.labels
namespace FormalLayers.layerBlocks end FormalLayers.layerBlocks
namespace FormalLayers.layerConstant end FormalLayers.layerConstant
namespace FormalLayers.layerIncome end FormalLayers.layerIncome
namespace FormalLayers.lengths end FormalLayers.lengths
namespace FormalLayers.localMoment end FormalLayers.localMoment
namespace FormalLayers.markFirst end FormalLayers.markFirst
namespace FormalLayers.markSecond end FormalLayers.markSecond
namespace FormalLayers.massBlocks end FormalLayers.massBlocks
namespace FormalLayers.massDue end FormalLayers.massDue
namespace FormalLayers.massExtra end FormalLayers.massExtra
namespace FormalLayers.massLimits end FormalLayers.massLimits
namespace FormalLayers.massRank end FormalLayers.massRank
namespace FormalLayers.massTerms end FormalLayers.massTerms
namespace FormalLayers.minUsed end FormalLayers.minUsed
namespace FormalLayers.momentCoeff end FormalLayers.momentCoeff
namespace FormalLayers.momentTerms end FormalLayers.momentTerms
namespace FormalLayers.momentWeight end FormalLayers.momentWeight
namespace FormalLayers.oneGraph end FormalLayers.oneGraph
namespace FormalLayers.orderBlock end FormalLayers.orderBlock
namespace FormalLayers.ordinary end FormalLayers.ordinary
namespace FormalLayers.ordinary_iff end FormalLayers.ordinary_iff
namespace FormalLayers.outer end FormalLayers.outer
namespace FormalLayers.pairBase end FormalLayers.pairBase
namespace FormalLayers.pairDue end FormalLayers.pairDue
namespace FormalLayers.pairOther end FormalLayers.pairOther
namespace FormalLayers.pairRank end FormalLayers.pairRank
namespace FormalLayers.pairRows end FormalLayers.pairRows
namespace FormalLayers.pairTerms end FormalLayers.pairTerms
namespace FormalLayers.pairs end FormalLayers.pairs
namespace FormalLayers.pathGraph end FormalLayers.pathGraph
namespace FormalLayers.pathRows end FormalLayers.pathRows
namespace FormalLayers.profileBlocks end FormalLayers.profileBlocks
namespace FormalLayers.profileConstant end FormalLayers.profileConstant
namespace FormalLayers.profileIncome end FormalLayers.profileIncome
namespace FormalLayers.properPart end FormalLayers.properPart
namespace FormalLayers.properSeparated end FormalLayers.properSeparated
namespace FormalLayers.qIncome end FormalLayers.qIncome
namespace FormalLayers.qTerms end FormalLayers.qTerms
namespace FormalLayers.qValue end FormalLayers.qValue
namespace FormalLayers.quad end FormalLayers.quad
namespace FormalLayers.rankReceipt end FormalLayers.rankReceipt
namespace FormalLayers.rankValue end FormalLayers.rankValue
namespace FormalLayers.ranks end FormalLayers.ranks
namespace FormalLayers.restorations end FormalLayers.restorations
namespace FormalLayers.restored end FormalLayers.restored
namespace FormalLayers.rowType end FormalLayers.rowType
namespace FormalLayers.sampleSize end FormalLayers.sampleSize
namespace FormalLayers.samples end FormalLayers.samples
namespace FormalLayers.secondDue end FormalLayers.secondDue
namespace FormalLayers.sepWeight end FormalLayers.sepWeight
namespace FormalLayers.singleMatch end FormalLayers.singleMatch
namespace FormalLayers.splitParts end FormalLayers.splitParts
namespace FormalLayers.sums end FormalLayers.sums
namespace FormalLayers.tailCount end FormalLayers.tailCount
namespace FormalLayers.tailDue end FormalLayers.tailDue
namespace FormalLayers.tailFreq end FormalLayers.tailFreq
namespace FormalLayers.tailPaid end FormalLayers.tailPaid
namespace FormalLayers.tailPay end FormalLayers.tailPay
namespace FormalLayers.tailTerms end FormalLayers.tailTerms
namespace FormalLayers.tailWeight end FormalLayers.tailWeight
namespace FormalLayers.triTerms end FormalLayers.triTerms
namespace FormalLayers.triangleGraph end FormalLayers.triangleGraph
namespace FormalLayers.twoGraph end FormalLayers.twoGraph
namespace FormalLayers.uIncome end FormalLayers.uIncome
namespace FormalLayers.uTerms end FormalLayers.uTerms
namespace FormalLayers.uValue end FormalLayers.uValue
namespace FormalLayers.unitRow end FormalLayers.unitRow
namespace FormalLayers.unmatched end FormalLayers.unmatched
namespace FormalLayers.unused end FormalLayers.unused
namespace FormalLayers.unusedFlag end FormalLayers.unusedFlag
namespace FormalLayers.unusedNum end FormalLayers.unusedNum
namespace FormalLayers.useScale end FormalLayers.useScale
namespace FormalLayers.used end FormalLayers.used
namespace FormalLayers.usesTerm end FormalLayers.usesTerm
namespace FormalLayers.vValue end FormalLayers.vValue
namespace FormalLayers.vacCost end FormalLayers.vacCost
namespace FormalLayers.vacancyBlocks end FormalLayers.vacancyBlocks
namespace FormalLayers.vacancyIncome end FormalLayers.vacancyIncome
namespace FormalLayers.vacancyNum end FormalLayers.vacancyNum
namespace FormalLayers.weightedMass end FormalLayers.weightedMass
namespace FormalLayers.weights end FormalLayers.weights
namespace FormalLayers.withLayers end FormalLayers.withLayers
namespace FormalLayers.witnesses end FormalLayers.witnesses
namespace FormalLayers.xy end FormalLayers.xy
namespace FormalLayers.xySet end FormalLayers.xySet
namespace FormalLayers.ySet end FormalLayers.ySet
namespace FormalLayers.zBlocks end FormalLayers.zBlocks
namespace FormalLayers.zConst end FormalLayers.zConst
namespace FormalLayers.zIncome end FormalLayers.zIncome
namespace FormalLayers.zSingle end FormalLayers.zSingle
namespace FormalLayers.zSlice end FormalLayers.zSlice
namespace FormalLayers.zValue end FormalLayers.zValue
namespace FormalLayers.zWeight end FormalLayers.zWeight
namespace FormalLayers.zeroGraph end FormalLayers.zeroGraph
namespace FormalSteps end FormalSteps
namespace FormalSteps.Layout end FormalSteps.Layout
namespace FormalSteps.Packing end FormalSteps.Packing
namespace FormalSteps.amount end FormalSteps.amount
namespace FormalSteps.around end FormalSteps.around
namespace FormalSteps.atSize end FormalSteps.atSize
namespace FormalSteps.degree end FormalSteps.degree
namespace FormalSteps.heads end FormalSteps.heads
namespace FormalSteps.initial end FormalSteps.initial
namespace FormalSteps.inputs end FormalSteps.inputs
namespace FormalSteps.isolatedCount end FormalSteps.isolatedCount
namespace FormalSteps.middle end FormalSteps.middle
namespace FormalSteps.middleCount end FormalSteps.middleCount
namespace FormalSteps.paid end FormalSteps.paid
namespace FormalSteps.pathCount end FormalSteps.pathCount
namespace FormalSteps.skipped end FormalSteps.skipped
namespace Research end Research
namespace Research.Modulus end Research.Modulus
namespace Research.Modulus.AffineEquivalent end Research.Modulus.AffineEquivalent
namespace Research.Modulus.BinaryForm end Research.Modulus.BinaryForm
namespace Research.Modulus.CoefficientCriterion end Research.Modulus.CoefficientCriterion
namespace Research.Modulus.Deletion end Research.Modulus.Deletion
namespace Research.Modulus.Deletion.Sends end Research.Modulus.Deletion.Sends
namespace Research.Modulus.Deletion.gain end Research.Modulus.Deletion.gain
namespace Research.Modulus.Deletion.p end Research.Modulus.Deletion.p
namespace Research.Modulus.Deletion.senders end Research.Modulus.Deletion.senders
namespace Research.Modulus.EvenException end Research.Modulus.EvenException
namespace Research.Modulus.Orbit end Research.Modulus.Orbit
namespace Research.Modulus.Orbit.Returns end Research.Modulus.Orbit.Returns
namespace Research.Modulus.Orbit.Stable end Research.Modulus.Orbit.Stable
namespace Research.Modulus.Orbit.increment end Research.Modulus.Orbit.increment
namespace Research.Modulus.Orbit.iterate end Research.Modulus.Orbit.iterate
namespace Research.Modulus.Orbit.kept end Research.Modulus.Orbit.kept
namespace Research.Modulus.Path end Research.Modulus.Path
namespace Research.Modulus.Path.Core end Research.Modulus.Path.Core
namespace Research.Modulus.Path.Moves end Research.Modulus.Path.Moves
namespace Research.Modulus.Path.Pay end Research.Modulus.Path.Pay
namespace Research.Modulus.Path.Test end Research.Modulus.Path.Test
namespace Research.Modulus.Path.boost end Research.Modulus.Path.boost
namespace Research.Modulus.Path.cost end Research.Modulus.Path.cost
namespace Research.Modulus.Path.fee end Research.Modulus.Path.fee
namespace Research.Modulus.Path.firstSet end Research.Modulus.Path.firstSet
namespace Research.Modulus.Path.hit end Research.Modulus.Path.hit
namespace Research.Modulus.Path.largeCap end Research.Modulus.Path.largeCap
namespace Research.Modulus.Path.primary end Research.Modulus.Path.primary
namespace Research.Modulus.Path.value end Research.Modulus.Path.value
namespace Research.Modulus.Path.weight end Research.Modulus.Path.weight
namespace Research.Modulus.SignedRows end Research.Modulus.SignedRows
namespace Research.Modulus.SignedRows.Adjacent end Research.Modulus.SignedRows.Adjacent
namespace Research.Modulus.SignedRows.Balanced end Research.Modulus.SignedRows.Balanced
namespace Research.Modulus.SignedRows.Board end Research.Modulus.SignedRows.Board
namespace Research.Modulus.SignedRows.Bpart end Research.Modulus.SignedRows.Bpart
namespace Research.Modulus.SignedRows.Cell end Research.Modulus.SignedRows.Cell
namespace Research.Modulus.SignedRows.Center end Research.Modulus.SignedRows.Center
namespace Research.Modulus.SignedRows.Clash end Research.Modulus.SignedRows.Clash
namespace Research.Modulus.SignedRows.Corner end Research.Modulus.SignedRows.Corner
namespace Research.Modulus.SignedRows.Cover end Research.Modulus.SignedRows.Cover
namespace Research.Modulus.SignedRows.Crossing end Research.Modulus.SignedRows.Crossing
namespace Research.Modulus.SignedRows.Edge end Research.Modulus.SignedRows.Edge
namespace Research.Modulus.SignedRows.ExactSwap end Research.Modulus.SignedRows.ExactSwap
namespace Research.Modulus.SignedRows.Extreme end Research.Modulus.SignedRows.Extreme
namespace Research.Modulus.SignedRows.Face end Research.Modulus.SignedRows.Face
namespace Research.Modulus.SignedRows.Fits end Research.Modulus.SignedRows.Fits
namespace Research.Modulus.SignedRows.Five end Research.Modulus.SignedRows.Five
namespace Research.Modulus.SignedRows.Fixed end Research.Modulus.SignedRows.Fixed
namespace Research.Modulus.SignedRows.Four end Research.Modulus.SignedRows.Four
namespace Research.Modulus.SignedRows.Gap end Research.Modulus.SignedRows.Gap
namespace Research.Modulus.SignedRows.HasC end Research.Modulus.SignedRows.HasC
namespace Research.Modulus.SignedRows.High end Research.Modulus.SignedRows.High
namespace Research.Modulus.SignedRows.Image end Research.Modulus.SignedRows.Image
namespace Research.Modulus.SignedRows.Internal end Research.Modulus.SignedRows.Internal
namespace Research.Modulus.SignedRows.Inverted end Research.Modulus.SignedRows.Inverted
namespace Research.Modulus.SignedRows.Matches end Research.Modulus.SignedRows.Matches
namespace Research.Modulus.SignedRows.Meets end Research.Modulus.SignedRows.Meets
namespace Research.Modulus.SignedRows.Mixed end Research.Modulus.SignedRows.Mixed
namespace Research.Modulus.SignedRows.Nested end Research.Modulus.SignedRows.Nested
namespace Research.Modulus.SignedRows.Oriented end Research.Modulus.SignedRows.Oriented
namespace Research.Modulus.SignedRows.Pairs end Research.Modulus.SignedRows.Pairs
namespace Research.Modulus.SignedRows.Rows end Research.Modulus.SignedRows.Rows
namespace Research.Modulus.SignedRows.Sep end Research.Modulus.SignedRows.Sep
namespace Research.Modulus.SignedRows.Six end Research.Modulus.SignedRows.Six
namespace Research.Modulus.SignedRows.Stable end Research.Modulus.SignedRows.Stable
namespace Research.Modulus.SignedRows.Test end Research.Modulus.SignedRows.Test
namespace Research.Modulus.SignedRows.TripleChoices end Research.Modulus.SignedRows.TripleChoices
namespace Research.Modulus.SignedRows.Within end Research.Modulus.SignedRows.Within
namespace Research.Modulus.SignedRows.aSet end Research.Modulus.SignedRows.aSet
namespace Research.Modulus.SignedRows.bSet end Research.Modulus.SignedRows.bSet
namespace Research.Modulus.SignedRows.block end Research.Modulus.SignedRows.block
namespace Research.Modulus.SignedRows.chosen end Research.Modulus.SignedRows.chosen
namespace Research.Modulus.SignedRows.coeff end Research.Modulus.SignedRows.coeff
namespace Research.Modulus.SignedRows.cost end Research.Modulus.SignedRows.cost
namespace Research.Modulus.SignedRows.disp end Research.Modulus.SignedRows.disp
namespace Research.Modulus.SignedRows.ind end Research.Modulus.SignedRows.ind
namespace Research.Modulus.SignedRows.interleave end Research.Modulus.SignedRows.interleave
namespace Research.Modulus.SignedRows.labelsB end Research.Modulus.SignedRows.labelsB
namespace Research.Modulus.SignedRows.localMass end Research.Modulus.SignedRows.localMass
namespace Research.Modulus.SignedRows.lost end Research.Modulus.SignedRows.lost
namespace Research.Modulus.SignedRows.marksA end Research.Modulus.SignedRows.marksA
namespace Research.Modulus.SignedRows.mass end Research.Modulus.SignedRows.mass
namespace Research.Modulus.SignedRows.matchValue end Research.Modulus.SignedRows.matchValue
namespace Research.Modulus.SignedRows.mean end Research.Modulus.SignedRows.mean
namespace Research.Modulus.SignedRows.nestingRatio end Research.Modulus.SignedRows.nestingRatio
namespace Research.Modulus.SignedRows.prob end Research.Modulus.SignedRows.prob
namespace Research.Modulus.SignedRows.ratio end Research.Modulus.SignedRows.ratio
namespace Research.Modulus.SignedRows.retained end Research.Modulus.SignedRows.retained
namespace Research.Modulus.SignedRows.saving end Research.Modulus.SignedRows.saving
namespace Research.Modulus.SignedRows.score end Research.Modulus.SignedRows.score
namespace Research.Modulus.SignedRows.siteC end Research.Modulus.SignedRows.siteC
namespace Research.Modulus.SignedRows.siteW end Research.Modulus.SignedRows.siteW
namespace Research.Modulus.SignedRows.small22 end Research.Modulus.SignedRows.small22
namespace Research.Modulus.SignedRows.total end Research.Modulus.SignedRows.total
namespace Research.Modulus.SignedRows.trim end Research.Modulus.SignedRows.trim
namespace Research.Modulus.SignedRows.weighted end Research.Modulus.SignedRows.weighted
namespace Research.Modulus.Small end Research.Modulus.Small
namespace Research.Modulus.Small.anchored end Research.Modulus.Small.anchored
namespace Research.Modulus.Small.board end Research.Modulus.Small.board
namespace Research.Modulus.Small.choices end Research.Modulus.Small.choices
namespace Research.Modulus.Small.layer end Research.Modulus.Small.layer
namespace Research.Modulus.Small.shiftMask end Research.Modulus.Small.shiftMask
namespace Research.Modulus.Small.shifts end Research.Modulus.Small.shifts
namespace Research.Modulus.Witness end Research.Modulus.Witness
namespace Research.Modulus.Witness.layer end Research.Modulus.Witness.layer
namespace Research.Modulus.Witness.shifts end Research.Modulus.Witness.shifts
namespace Research.Modulus.binaryCoins end Research.Modulus.binaryCoins
namespace Research.Modulus.coefficient_moduli end Research.Modulus.coefficient_moduli
namespace Research.Modulus.evenCycle end Research.Modulus.evenCycle
namespace Research.Modulus.foldMap end Research.Modulus.foldMap
namespace Research.Modulus.wordHeight end Research.Modulus.wordHeight
end

section -- FormalLayers.Linear
namespace FormalLayers

open Finset
variable {R : Type}

noncomputable section
open Classical

/-- Select one of the rows of an expression linear in the row weights. -/
def unitRow (r : R) : R → ℝ := fun i => if r = i then 1 else 0

end

/-- No sign convention on the input witness is required for soundness. -/
def weights (eqn : R → Bool) (y : R → ℤ) (r : R) : ℤ :=
  if eqn r then y r else max 0 (y r)

noncomputable def Meets (eqn : R → Bool) (f : (R → ℝ) → ℝ) : Prop :=
  ∀ r, if eqn r then f (unitRow r) = 0 else f (unitRow r) ≤ 0

/-- An entry of a sparse column, given with an explicit positive denominator
in the applications. The zero denominator convention is harmless too. -/
structure Term (R : Type) where
  row : R
  numerator : ℤ
  denominator : ℕ := 1

abbrev Col (R : Type) := List (Term R)

noncomputable def evalCol (a : Col R) (w : R → ℝ) : ℝ :=
  (a.map fun t => (t.numerator : ℝ) / t.denominator * w t.row).sum

/-- Round each signed contribution down. This is safe even when the
coefficient or multiplier is negative. -/
def floorTerm (w : R → ℤ) (t : Term R) : ℤ :=
  (t.numerator * w t.row) / (t.denominator : ℤ)

def floorCol (w : R → ℤ) : Col R → ℤ
  | [] => 0
  | t :: ts => floorTerm w t + floorCol w ts

end FormalLayers
end

section -- FormalLayers.Blocks
namespace FormalLayers

def quad {α : Type} [Ring α] (c b a y : α) : α := c + b*y + a*(y*(y-1))

def quadBound (c b a : ℤ) (stop : ℕ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then c
  else
    let k := (2*a-1-b) / (2*a)
    if 0 ≤ a ∧ b+2*a*(k-1) ≤ 0 ∧ 0 ≤ b+2*a*k then quad c b a k
    else c + min 0 b*stop + min 0 a*(stop*stop)

variable {R V : Type}

/-- The run index takes the values start through start + count - 1. -/
inductive Block (R V : Type) where
  | scalar (var : V) (column : Col R)
  | run (start count : ℕ) (var : ℕ → V) (constant linear quadratic : Col R)

def Bounded (x : V → ℝ) : Prop := ∀ v, 0 ≤ x v ∧ x v ≤ 1

noncomputable def Block.value (x : V → ℝ) (w : R → ℝ) : Block R V → ℝ
  | .scalar v c => x v * evalCol c w
  | .run start count v c b a => ((List.range' start count).map fun y =>
      x (v y) * quad (evalCol c w) (evalCol b w) (evalCol a w) (y : ℝ)).sum

def Block.lower (w : R → ℤ) : Block R V → ℤ
  | .scalar _ c => min 0 (floorCol w c)
  | .run start count _ c b a =>
    count * min 0 (quadBound (floorCol w c) (floorCol w b) (floorCol w a) (start+count))

structure System (R V : Type) where
  eqn : R → Bool
  fixed : Col R
  blocks : List (Block R V)

noncomputable def System.eval (s : System R V) (x : V → ℝ) (w : R → ℝ) : ℝ :=
  evalCol s.fixed w + (s.blocks.map (Block.value x w)).sum

/-- All variables belong to [0,1] and every row of the system holds. -/
noncomputable def System.Feasible (s : System R V) (x : V → ℝ) : Prop :=
  Bounded x ∧ Meets s.eqn (s.eval x)

def blockSum (w : R → ℤ) : List (Block R V) → ℤ
  | [] => 0
  | g :: gs => Block.lower w g + blockSum w gs

def System.score (s : System R V) (y : R → ℤ) : ℤ :=
  let w := weights s.eqn y
  floorCol w s.fixed + blockSum w s.blocks

end FormalLayers
end

section -- FormalLayers.Profile
namespace FormalLayers

/-- Faster than unfolding Pascal recursion inside a closed kernel proof. -/
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

def pairs (n : ℕ) : ℕ := n*(n-1)/2

inductive Var where
  | p (m j : ℤ)
  | mass (m j : ℤ) (t r : ℕ)
  | exchange (t r : ℕ)
  | tri
  | U (s : ℕ)
  | q (k : ℕ)
  | vacancy (s x : ℕ)
  | Z (s x y : ℕ)
  deriving Repr

inductive Limit where
  | separation | twos | threes | mass | slope | proper | properSep | endpoint | joint
  deriving Repr

inductive Row where
  | total | helpers | orderThree
  | cap (m j : ℤ) (kind : Limit)
  | rank (t r : ℕ)
  | siblings | domain
  | triangle | isolated | last (j : ℕ)
  | five | six | together
  | small | noneSix | oneSix | excludeFive | pathMin | pathMax | four | three
  | opposite (s : ℕ) | middle
  | support (s : ℕ) | plain (s : ℕ) | triple (s : ℕ)
  | moment (s i : ℕ)
  | vacant (s x : ℕ) | growth (s : ℕ) | uses (s : ℕ)
  | complement (k : ℕ) | deletion (k : ℕ)
  | tail7x | tail7y | tail10a | tail10b | tail10c | tail12
  deriving Repr

def Row.eqn : Row → Bool
  | .total | .helpers | .rank .. | .plain .. | .triple .. | .moment .. | .uses .. => true
  | _ => false

abbrev C := Col Row
abbrev Part := Block Row Var

/-- A signed numerator and its denominator. -/
def e (row : Row) (num : ℤ) (den : ℕ := 1) : Term Row := ⟨row, num, den⟩

def classes : List (ℤ × ℤ) :=
  [(-1,-2), (-1,0), (-1,1), (-1,2), (-1,3), (-1,4), (-1,5),
    (0,0), (0,1), (1,0), (1,1), (1,2), (1,3), (1,4), (2,-2), (2,0)]

def higherClasses : List (ℤ × ℤ) := classes.filter fun p => decide (p.1 ≤ 0)

/-- The second coordinate runs from one to floor((n+t-2)/2). -/
def ranks (n : ℕ) : List (ℕ × ℕ) :=
  [0,1,2].flatMap fun t =>
    (List.range' 1 ((n+t-2)/2)).map fun r => (t,r)

/-- The p-coefficients in E3--E7, with B = 67/256 and B+δ = 137/512. -/
def classLimits (m j : ℤ) : C :=
  let r := Row.cap m j
  if m = 0 then
    [e (r .separation) (-1), e (r .twos) (-1), e (r .threes) (j-3),
     e (r .mass) (-67) 1024, e (r .slope) (-137) 2048]
  else if m = -1 then
    [e (r .separation) (-1), e (r .twos) (if 3 ≤ j then -2 else -3),
     e (r .mass) (-67) 256, e (r .slope) (-137) 512] ++
    (if j ≤ 0 then [] else
      [e (r .proper) (if j = 1 then -9 else -1)
        (if j = 1 then 64 else 2^(j.toNat+2)), e (r .properSep) (-1)] ++
      (if 2 ≤ j then [e (r .endpoint) (-9) 64, e (r .joint) (-9) 64,
        e (r .joint) (-1) (2^(j.toNat+2))] else []))
  else []

/-- Contributions of an arbitrary variable to I'4, I5, I6 and hence to
E11--E12 and to the right sides of the special pivot tails. H = d I6 / 6. -/
def incidences (n : ℕ) (i4 i5 i6 : ℤ) : C :=
  let d : ℤ := pairs n
  let six := d*i6
  [e .five i5, e .six i6] ++
  (if n ≤ 13 then [e .together (6*i5+5*i6)] else []) ++
  (if n ≤ 9 then [e .noneSix i6] else []) ++
  (if n ≤ 14 then [e .oneSix i6] else []) ++
  (if n ≤ 12 then [e .excludeFive i5, e .excludeFive (5*↑(n/5)*i6) 6] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then
    [e .pathMin (↑(12-n)*six) 6, e .pathMax (-2*six) 6] else []) ++
  (if n = 10 then
    [e .four (d*i4), e .four (8*six) 6, e .three (27*six) 6,
     e .tail10a (4*six) (6*2^n), e .tail10b (10*six) (6*2^n),
     e .tail10c (8*six) (6*2^n)] else []) ++
  (if n = 12 then [e .tail12 (36*six) (6*2^n)] else [])

/-- Coefficients of an unordered pair fraction p_{m,j}. -/
def pairTerms (n : ℕ) (m j : ℤ) : C :=
  let d : ℤ := pairs n
  let v (k : ℤ) : ℤ := if m = -1 ∧ j = k then 1 else 0
  let b (k : ℤ) : ℤ := if m = 1 ∧ j = k then 1 else 0
  [e .total 1, e .helpers (↑j.natAbs - if m = 0 then 2 else 0)] ++
  (if m = 2 then [e .orderThree d] else []) ++
  classLimits m j ++
  (if 0 ≤ m then [e (.rank m.toNat 1) 1 4] else []) ++
  (if (m = 0 ∨ m = 1) ∧ j = 1 then [e .siblings (-1)] else []) ++
  (if 3 ≤ j then [e .domain 1] else if j = 2 then [e .domain 1 3] else []) ++
  [e .triangle (-b 2), e .isolated (-3*(v 4-b 4))] ++
  (if 2 ≤ j ∧ j ≤ 4 then [e (.last j.toNat) (b j - v j)] else []) ++
  incidences n (v 3-b 3+2*b 2) (v 4-b 4+2*b 3) (v 5+2*b 4) ++
  (if n ≤ 7 then [e .small (3*(v 4-b 4)+b 3)] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then [e .pathMin (-d*b 4), e .pathMax (d*b 4)] else []) ++
  (if n = 10 then [e .three (d*v 2)] else []) ++
  (if n = 12 then [e .tail12 (-10*d*b 4) (2^n)] else [])

def triTerms (n : ℕ) : C :=
  [e .triangle 1, e .isolated 2, e (.last 2) (-1)] ++
  incidences n (-2) 1 0 ++
  (if n ≤ 7 then [e .small (-2)] else []) ++
  (if n = 7 then [e .tail7x 21 (2^n), e .tail7y 7 (2^n)] else [])

/-- With a proper match the twos coefficient at either slope is
1-16(1/12-B/4) = 137/192. The slope increment is 16δ = 3/32. -/
def massLimits (m j : ℤ) (t r : ℕ) : C :=
  let f := Row.cap m j
  let h := if m = 0 then 1 else 0
  let sep := binom (2*r-t-2*h) (r-h-(if t = 2 then 1 else 0))
  [e (f .separation) (4^r) sep] ++
  (if r = 2 then [e (f .twos) 16] else []) ++
  (if m = 0 then
    if r = 2 then [e (f .threes) 32, e (f .mass) 137 192, e (f .slope) 137 192]
    else if r = 3 then [e (f .threes) 64, e (f .mass) 1, e (f .slope) 35 32]
    else [e (f .mass) 1, e (f .slope) 1]
  else
    [e (f .mass) 1, if r = 2 then e (f .slope) 35 32 else e (f .slope) 1] ++
    (if 1 ≤ j ∧ t = 0 then
      [e (f .proper) 1, e (f .properSep) (4^r) (binom (2*r-j.toNat) r)] else []) ++
    (if 2 ≤ j then [e (f .joint) 1] ++
      (if t = 2 ∨ r < j.toNat then [e (f .endpoint) 1] else []) else []))

def massTerms (m j : ℤ) (t r : ℕ) : C :=
  [e (.rank t r) 1] ++ massLimits m j t r ++
  (if m = 0 ∧ j = 1 ∧ r = 2 then [e .siblings 32] else []) ++
  (if m = -1 ∧ 2 ≤ j ∧ j ≤ 4 ∧ t = 0 then [e (.last j.toNat) (2^(j.toNat+2))] else [])

def massAllowed (m j : ℤ) (t r : ℕ) : Prop :=
  r ≥ 2 ∧ (t ≠ 0 ∨ (j ≠ -2 ∧ r ≥ j.toNat ∧ ¬(m = 0 ∧ j = 1)))

instance (m j : ℤ) (t r : ℕ) : Decidable (massAllowed m j t r) := by
  unfold massAllowed
  infer_instance

def massBlocks (n : ℕ) : List Part :=
  higherClasses.flatMap fun p =>
    ((ranks n).filter fun z => decide (massAllowed p.1 p.2 z.1 z.2)).map fun z =>
      .scalar (.mass p.1 p.2 z.1 z.2) (massTerms p.1 p.2 z.1 z.2)

def profileBlocks (n : ℕ) : List Part :=
  (.scalar .tri (triTerms n)) ::
  ((classes.map fun p => .scalar (.p p.1 p.2) (pairTerms n p.1 p.2)) ++ massBlocks n)

/-- Negatives of the right-hand sides of E2 through E12. -/
def profileConstant (n : ℕ) : C :=
  let d := pairs n
  [e .total (-1), e .orderThree (-1), e .siblings (-2) d, e .domain (-(n : ℤ)) d,
   e .five (-5*↑(n/5)) d, e .six (-6*↑(n/6)) d] ++
  (if n ≤ 13 then [e .together (-30*↑(n/5)) d] else []) ++
  (if n ≤ 14 then [e .oneSix (-6) d] else []) ++
  (if n ≤ 12 then [e .excludeFive (-5*↑(n/5)) d] else []) ++
  (if n = 10 then [e .four (-8), e .three (-30)] else [])

end FormalLayers
end

section -- Research
namespace Research

namespace Modulus
open Finset

def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}

end Modulus
end Research
end

section -- FormalCuts.Words
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def wordVal (w : Multiset G) : G × ℕ := (w.sum, w.card)

def Supported (A : Finset G) (w : Multiset G) : Prop :=
  ∀ x ∈ w, x ∈ A

def UniqueSums (A : Finset G) : Prop :=
  ∀ {v w : Multiset G}, v ≤ A.val → Supported A w → wordVal v = wordVal w → v = w

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

section
omit [AddCommGroup G] [DecidableEq G]

end

def stamp (S : Finset G) (b : G) : G × ℕ := wordVal S.val + (b,1)

def pivots (A : Finset G) (z : G × ℕ) : Finset G :=
  A.filter fun b => ∃ S : Finset G, S ⊆ A ∧ b ∈ S ∧ stamp S b = z

def Used (A : Finset G) (a : G) (z : G × ℕ) : Prop :=
  ∃ w : Multiset G, Supported A w ∧ wordVal (a ::ₘ w) = z

end
end FormalCuts
end

section -- FormalCuts.BaseGraph
namespace FormalCuts
open Finset
noncomputable section

def cost (n l r : ℝ) : ℝ := n / (2 * (1 + max l r))

variable {α β : Type*} [Fintype α] [Fintype β]

end
end FormalCuts
end

section -- FormalCuts.Bernstein
namespace FormalCuts

variable {X : Type}

noncomputable def step (r : Bool) (z : ℝ) : ℝ := if r then (1+z)/2 else z/2

set_option maxHeartbeats 1500000

abbrev C3 (X : Type) := X × X × X × X

def lift3 (f : X → X) (p : C3 X) : C3 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2)

def check3 (positive : X → Bool) (p : C3 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2

def half3 [AddCommMonoid X] (r : Bool) (p : C3 X) : C3 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2,
      (8 : ℕ) • p.2.2.2)
  else
    ((8 : ℕ) • p.1,
      (12 : ℕ) • p.1 + (4 : ℕ) • p.2.1,
      (6 : ℕ) • p.1 + (4 : ℕ) • p.2.1 + (2 : ℕ) • p.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2)

section
variable [AddCommMonoid X]

end

abbrev C4 (X : Type) := X × X × X × X × X

def lift4 (f : X → X) (p : C4 X) : C4 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2)

def check4 (positive : X → Bool) (p : C4 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2

def half4 [AddCommMonoid X] (r : Bool) (p : C4 X) : C4 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2)
  else
    ((16 : ℕ) • p.1,
      (32 : ℕ) • p.1 + (8 : ℕ) • p.2.1,
      (24 : ℕ) • p.1 + (12 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1,
      (8 : ℕ) • p.1 + (6 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (2 : ℕ) • p.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2)

section
variable [AddCommMonoid X]

end

abbrev C5 (X : Type) := X × X × X × X × X × X

def lift5 (f : X → X) (p : C5 X) : C5 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2)

def check5 (positive : X → Bool) (p : C5 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2

def half5 [AddCommMonoid X] (r : Bool) (p : C5 X) : C5 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2.1 + (10 : ℕ) • p.2.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2.1 + (40 : ℕ) • p.2.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2,
      (32 : ℕ) • p.2.2.2.2.2)
  else
    ((32 : ℕ) • p.1,
      (80 : ℕ) • p.1 + (16 : ℕ) • p.2.1,
      (80 : ℕ) • p.1 + (32 : ℕ) • p.2.1 + (8 : ℕ) • p.2.2.1,
      (40 : ℕ) • p.1 + (24 : ℕ) • p.2.1 + (12 : ℕ) • p.2.2.1 + (4 : ℕ) • p.2.2.2.1,
      (10 : ℕ) • p.1 + (8 : ℕ) • p.2.1 + (6 : ℕ) • p.2.2.1 + (4 : ℕ) • p.2.2.2.1 + (2 : ℕ) • p.2.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2)

section
variable [AddCommMonoid X]

end

section
variable [AddCommMonoid X]

end

end FormalCuts
end

section -- FormalCuts.Four
namespace FormalCuts.Four

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Net := (C5 (C4 (C3 (C3 ℤ))))

def positive : Net → Bool := (check5 (check4 (check3 (check3 (fun z : ℤ => decide (0 ≤ z))))))

inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)
  | cut2 (l r : Tree)
  | cut3 (l r : Tree)

noncomputable def verify : Tree → Net → Bool
  | .leaf, p => positive p
  | .cut0 l r, p => verify l ((half5 false) p) && verify r ((half5 true) p)
  | .cut1 l r, p => verify l ((lift5 (half4 false)) p) && verify r ((lift5 (half4 true)) p)
  | .cut2 l r, p => verify l ((lift5 (lift4 (half3 false))) p) && verify r ((lift5 (lift4 (half3 true))) p)
  | .cut3 l r, p => verify l ((lift5 (lift4 (lift3 (half3 false)))) p) && verify r ((lift5 (lift4 (lift3 (half3 true)))) p)

end FormalCuts.Four
end

section -- FormalCuts.SignFour
namespace FormalCuts.Four

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

def poly000 : (C3 ℤ) :=
    (3093, 11196, 17129, 10218)

def poly001 : (C3 ℤ) :=
    (6999, 32468, 47987, 26094)

def poly002 : (C3 ℤ) :=
    (6999, 32468, 47987, 26094)

def poly003 : (C3 ℤ) :=
    (3093, 11196, 17129, 10218)

def poly00 : (C3 (C3 ℤ)) :=
    (poly000, poly001, poly002, poly003)

def poly010 : (C3 ℤ) :=
    (12372, 49496, 82052, 49096)

def poly011 : (C3 ℤ) :=
    (27996, 140168, 219036, 117368)

def poly012 : (C3 ℤ) :=
    (27996, 136328, 205516, 105688)

def poly013 : (C3 ℤ) :=
    (12372, 45656, 68532, 37416)

def poly01 : (C3 (C3 ℤ)) :=
    (poly010, poly011, poly012, poly013)

def poly020 : (C3 ℤ) :=
    (18558, 77434, 133898, 82524)

def poly021 : (C3 ℤ) :=
    (41994, 220902, 360254, 196852)

def poly022 : (C3 ℤ) :=
    (41994, 216222, 339214, 173492)

def poly023 : (C3 ℤ) :=
    (18558, 72754, 112858, 59164)

def poly02 : (C3 (C3 ℤ)) :=
    (poly020, poly021, poly022, poly023)

def poly030 : (C3 ℤ) :=
    (12372, 49964, 86556, 56232)

def poly031 : (C3 ℤ) :=
    (27996, 143572, 232548, 130776)

def poly032 : (C3 ℤ) :=
    (27996, 141732, 219028, 111096)

def poly033 : (C3 ℤ) :=
    (12372, 48124, 73036, 36552)

def poly03 : (C3 (C3 ℤ)) :=
    (poly030, poly031, poly032, poly033)

def poly040 : (C3 ℤ) :=
    (3093, 15130, 30481, 21186)

def poly041 : (C3 ℤ) :=
    (6999, 41270, 76043, 46998)

def poly042 : (C3 ℤ) :=
    (6999, 38270, 64043, 34998)

def poly043 : (C3 ℤ) :=
    (3093, 12130, 18481, 9186)

def poly04 : (C3 (C3 ℤ)) :=
    (poly040, poly041, poly042, poly043)

def poly0 : (C4 (C3 (C3 ℤ))) :=
    (poly00, poly01, poly02, poly03, poly04)

def poly100 : (C3 ℤ) :=
    (15465, 56852, 85661, 47634)

def poly101 : (C3 ℤ) :=
    (94295, 38396, -33597, 153582)

def poly102 : (C3 ℤ) :=
    (-74405, -200164, -647177, -268938)

def poly103 : (C3 ℤ) :=
    (74765, -69708, -187919, 81114)

def poly10 : (C3 (C3 ℤ)) :=
    (poly100, poly101, poly102, poly103)

def poly110 : (C3 ℤ) :=
    (61860, 242184, 383972, 214088)

def poly111 : (C3 ℤ) :=
    (377180, 649912, 1275596, 1448984)

def poly112 : (C3 ℤ) :=
    (-297620, -236328, -1244724, -645096)

def poly113 : (C3 ℤ) :=
    (299060, -196056, -776348, -55992)

def poly11 : (C3 (C3 ℤ)) :=
    (poly110, poly111, poly112, poly113)

def poly120 : (C3 ℤ) :=
    (92790, 371550, 607030, 350180)

def poly121 : (C3 ℤ) :=
    (565770, 1326090, 3090810, 3123420)

def poly122 : (C3 ℤ) :=
    (-446430, 431130, 318530, 261100)

def poly123 : (C3 ℤ) :=
    (448590, 148590, -125250, 223860)

def poly12 : (C3 (C3 ℤ)) :=
    (poly120, poly121, poly122, poly123)

def poly130 : (C3 ℤ) :=
    (61860, 233656, 373888, 228032)

def poly131 : (C3 ℤ) :=
    (377180, 687128, 1713744, 2176416)

def poly132 : (C3 ℤ) :=
    (-297620, 63688, -338176, -32064)

def poly133 : (C3 ℤ) :=
    (299060, 58216, -318032, -156448)

def poly13 : (C3 (C3 ℤ)) :=
    (poly130, poly131, poly132, poly133)

def poly140 : (C3 ℤ) :=
    (15465, 68938, 129669, 87306)

def poly141 : (C3 ℤ) :=
    (94295, 457054, 1385627, 1317398)

def poly142 : (C3 ℤ) :=
    (-74405, 300894, 859247, 739678)

def poly143 : (C3 ℤ) :=
    (74765, 24778, -56711, -34414)

def poly14 : (C3 (C3 ℤ)) :=
    (poly140, poly141, poly142, poly143)

def poly1 : (C4 (C3 (C3 ℤ))) :=
    (poly10, poly11, poly12, poly13, poly14)

def poly200 : (C3 ℤ) :=
    (30930, 118410, 181390, 96580)

def poly201 : (C3 ℤ) :=
    (307190, -81850, -602070, 20780)

def poly202 : (C3 ℤ) :=
    (-367610, -571730, -1722310, -858580)

def poly203 : (C3 ℤ) :=
    (268130, 76530, 421150, 1041220)

def poly20 : (C3 (C3 ℤ)) :=
    (poly200, poly201, poly202, poly203)

def poly210 : (C3 ℤ) :=
    (123720, 493124, 778012, 413288)

def poly211 : (C3 ℤ) :=
    (1228760, 697052, 387076, 1576024)

def poly212 : (C3 ℤ) :=
    (-1470440, -1832468, -6863884, -5201416)

def poly213 : (C3 ℤ) :=
    (1072520, -244396, -1032948, 931848)

def poly21 : (C3 (C3 ℤ)) :=
    (poly210, poly211, poly212, poly213)

def poly220 : (C3 ℤ) :=
    (185580, 752132, 1216856, 669824)

def poly221 : (C3 ℤ) :=
    (1843140, 1607116, 2762728, 4482112)

def poly222 : (C3 ℤ) :=
    (-2205660, -1030964, -5785112, -5651648)

def poly223 : (C3 ℤ) :=
    (1608780, 802052, 829016, 1480064)

def poly22 : (C3 (C3 ℤ)) :=
    (poly220, poly221, poly222, poly223)

def poly230 : (C3 ℤ) :=
    (123720, 469332, 737636, 427704)

def poly231 : (C3 ℤ) :=
    (1228760, -233924, -1132852, 2260072)

def poly232 : (C3 ℤ) :=
    (-1470440, -2223044, -7982612, -5876568)

def poly233 : (C3 ℤ) :=
    (1072520, 272212, -672124, -412936)

def poly23 : (C3 (C3 ℤ)) :=
    (poly230, poly231, poly232, poly233)

def poly240 : (C3 ℤ) :=
    (30930, 134914, 246402, 160588)

def poly241 : (C3 ℤ) :=
    (307190, 766862, 2580566, 2991204)

def poly242 : (C3 ℤ) :=
    (-367610, 276182, 847926, 890244)

def poly243 : (C3 ℤ) :=
    (268130, 92234, -126238, -116372)

def poly24 : (C3 (C3 ℤ)) :=
    (poly240, poly241, poly242, poly243)

def poly2 : (C4 (C3 (C3 ℤ))) :=
    (poly20, poly21, poly22, poly23, poly24)

def poly300 : (C3 ℤ) :=
    (30930, 120878, 185894, 95716)

def poly301 : (C3 ℤ) :=
    (425790, 133354, -155958, 200988)

def poly302 : (C3 ℤ) :=
    (-586410, -288726, -771598, -239572)

def poly303 : (C3 ℤ) :=
    (386730, 370798, 1610254, 2391156)

def poly30 : (C3 (C3 ℤ)) :=
    (poly300, poly301, poly302, poly303)

def poly310 : (C3 ℤ) :=
    (123720, 498128, 781424, 400096)

def poly311 : (C3 ℤ) :=
    (1703160, 1472864, 1796512, 1886848)

def poly312 : (C3 ℤ) :=
    (-2345640, -1823856, -7071248, -6252192)

def poly313 : (C3 ℤ) :=
    (1546920, -110592, 73664, 3205056)

def poly31 : (C3 (C3 ℤ)) :=
    (poly310, poly311, poly312, poly313)

def poly320 : (C3 ℤ) :=
    (185580, 763336, 1233068, 657432)

def poly321 : (C3 ℤ) :=
    (2554740, 3004728, 5828564, 5916136)

def poly322 : (C3 ℤ) :=
    (-3518460, -245352, -4078076, -6282424)

def poly323 : (C3 ℤ) :=
    (2320380, 1545256, 3566428, 4874872)

def poly32 : (C3 (C3 ℤ)) :=
    (poly320, poly321, poly322, poly323)

def poly330 : (C3 ℤ) :=
    (123720, 478000, 752040, 421840)

def poly331 : (C3 ℤ) :=
    (1703160, -27120, -810440, 2672880)

def poly332 : (C3 ℤ) :=
    (-2345640, -2163440, -7997000, -6745360)

def poly333 : (C3 ℤ) :=
    (1546920, 1029680, 1725480, 1947600)

def poly33 : (C3 (C3 ℤ)) :=
    (poly330, poly331, poly332, poly333)

def poly340 : (C3 ℤ) :=
    (30930, 134914, 243502, 154788)

def poly341 : (C3 ℤ) :=
    (425790, 996662, 3380466, 3820604)

def poly342 : (C3 ℤ) :=
    (-586410, 595782, 1928426, 1622444)

def poly343 : (C3 ℤ) :=
    (386730, 406034, 831462, 692628)

def poly34 : (C3 (C3 ℤ)) :=
    (poly340, poly341, poly342, poly343)

def poly3 : (C4 (C3 (C3 ℤ))) :=
    (poly30, poly31, poly32, poly33, poly34)

def poly400 : (C3 ℤ) :=
    (15465, 60254, 91517, 45738)

def poly401 : (C3 ℤ) :=
    (272195, -7598, -413329, -198706)

def poly402 : (C3 ℤ) :=
    (-402605, -454358, -1092209, -367826)

def poly403 : (C3 ℤ) :=
    (252665, 61494, 772637, 1700618)

def poly40 : (C3 (C3 ℤ)) :=
    (poly400, poly401, poly402, poly403)

def poly410 : (C3 ℤ) :=
    (61860, 247340, 382040, 189600)

def poly411 : (C3 ℤ) :=
    (1088780, 478980, -384200, -294080)

def poly412 : (C3 ℤ) :=
    (-1610420, -2953660, -9086520, -6361760)

def poly413 : (C3 ℤ) :=
    (1010660, -1393300, -2880280, 1417920)

def poly41 : (C3 (C3 ℤ)) :=
    (poly410, poly411, poly412, poly413)

def poly420 : (C3 ℤ) :=
    (92790, 383106, 615598, 321092)

def poly421 : (C3 ℤ) :=
    (1633170, 1631358, 2661114, 2382156)

def poly422 : (C3 ℤ) :=
    (-2415630, -2509002, -8486566, -6942164)

def poly423 : (C3 ℤ) :=
    (1515990, -1069254, -2372082, 1940772)

def poly42 : (C3 (C3 ℤ)) :=
    (poly420, poly421, poly422, poly423)

def poly430 : (C3 ℤ) :=
    (61860, 242008, 381544, 209936)

def poly431 : (C3 ℤ) :=
    (1088780, -56216, -733288, 1148528)

def poly432 : (C3 ℤ) :=
    (-1610420, -2608056, -7983208, -5537552)

def poly433 : (C3 ℤ) :=
    (1010660, -517832, -1428376, 819856)

def poly43 : (C3 (C3 ℤ)) :=
    (poly430, poly431, poly432, poly433)

def poly440 : (C3 ℤ) :=
    (15465, 67488, 120969, 75706)

def poly441 : (C3 ℤ) :=
    (272195, 573504, 1958227, 2219998)

def poly442 : (C3 ℤ) :=
    (-402605, 86144, 562547, 779678)

def poly443 : (C3 ℤ) :=
    (252665, 28128, 85289, 459386)

def poly44 : (C3 (C3 ℤ)) :=
    (poly440, poly441, poly442, poly443)

def poly4 : (C4 (C3 (C3 ℤ))) :=
    (poly40, poly41, poly42, poly43, poly44)

def poly500 : (C3 ℤ) :=
    (3093, 12130, 18481, 9186)

def poly501 : (C3 ℤ) :=
    (66299, 1270, -87857, -46402)

def poly502 : (C3 ℤ) :=
    (-102401, 155270, 632243, 628198)

def poly503 : (C3 ℤ) :=
    (62393, 278130, 1078581, 1139786)

def poly50 : (C3 (C3 ℤ)) :=
    (poly500, poly501, poly502, poly503)

def poly510 : (C3 ℤ) :=
    (12372, 49648, 76708, 37800)

def poly511 : (C3 ℤ) :=
    (265196, 113424, -90196, -96520)

def poly512 : (C3 ℤ) :=
    (-409604, 50384, 491084, 719800)

def poly513 : (C3 ℤ) :=
    (249572, 434608, 2017988, 2678120)

def poly51 : (C3 (C3 ℤ)) :=
    (poly510, poly511, poly512, poly513)

def poly520 : (C3 ℤ) :=
    (18558, 77786, 126254, 65828)

def poly521 : (C3 ℤ) :=
    (397794, 508558, 1004722, 781564)

def poly522 : (C3 ℤ) :=
    (-614406, 450478, 1707082, 1521004)

def poly523 : (C3 ℤ) :=
    (374358, 691706, 2868614, 3541268)

def poly52 : (C3 (C3 ℤ)) :=
    (poly520, poly521, poly522, poly523)

def poly530 : (C3 ℤ) :=
    (12372, 49648, 79808, 44000)

def poly531 : (C3 ℤ) :=
    (265196, 113424, 223104, 530080)

def poly532 : (C3 ℤ) :=
    (-409604, 50384, 508384, 754400)

def poly533 : (C3 ℤ) :=
    (249572, 434608, 1725088, 2092320)

def poly53 : (C3 (C3 ℤ)) :=
    (poly530, poly531, poly532, poly533)

def poly540 : (C3 ℤ) :=
    (3093, 13680, 24681, 15386)

def poly541 : (C3 ℤ) :=
    (66299, 157920, 538743, 580198)

def poly542 : (C3 ℤ) :=
    (-102401, 163920, 666843, 662798)

def poly543 : (C3 ℤ) :=
    (62393, 131680, 492781, 553986)

def poly54 : (C3 (C3 ℤ)) :=
    (poly540, poly541, poly542, poly543)

def poly5 : (C4 (C3 (C3 ℤ))) :=
    (poly50, poly51, poly52, poly53, poly54)

def poly : (C5 (C4 (C3 (C3 ℤ)))) :=
    (poly0, poly1, poly2, poly3, poly4, poly5)

def witness : Tree :=
    (.cut0 (.cut2 (.cut1 (.cut3 (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf (.cut3 .leaf .leaf)) (.cut3 .leaf (.cut0 (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf .leaf)) .leaf))) (.cut3 .leaf (.cut2 .leaf (.cut1 .leaf .leaf)))) .leaf))) (.cut2 .leaf (.cut3 .leaf (.cut1 .leaf .leaf)))))) (.cut0 .leaf .leaf))) (.cut2 .leaf (.cut1 (.cut0 .leaf (.cut2 .leaf (.cut3 (.cut0 (.cut1 (.cut2 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)) .leaf) (.cut1 .leaf .leaf)) .leaf))) (.cut0 .leaf (.cut3 .leaf .leaf))))) (.cut3 .leaf .leaf)) (.cut1 (.cut3 (.cut0 (.cut1 (.cut3 .leaf (.cut2 (.cut2 (.cut3 .leaf (.cut1 (.cut2 (.cut3 .leaf .leaf) .leaf) .leaf)) (.cut3 .leaf .leaf)) .leaf)) (.cut2 .leaf .leaf)) (.cut3 (.cut2 .leaf .leaf) (.cut1 (.cut2 (.cut2 (.cut0 (.cut3 (.cut1 .leaf .leaf) (.cut1 (.cut0 (.cut2 (.cut3 (.cut1 (.cut0 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)) .leaf) (.cut1 (.cut0 (.cut2 (.cut3 (.cut1 (.cut2 (.cut0 .leaf (.cut3 .leaf .leaf)) (.cut0 .leaf .leaf)) .leaf) (.cut1 (.cut0 .leaf (.cut2 .leaf .leaf)) .leaf)) (.cut3 .leaf .leaf)) (.cut2 (.cut1 (.cut3 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)) (.cut3 (.cut0 .leaf .leaf) .leaf)) (.cut1 .leaf (.cut3 .leaf .leaf)))) (.cut2 (.cut0 .leaf .leaf) (.cut0 .leaf (.cut3 .leaf .leaf))))) (.cut3 .leaf (.cut1 .leaf .leaf))) (.cut2 (.cut3 (.cut1 .leaf .leaf) (.cut1 (.cut2 .leaf .leaf) (.cut2 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)))) (.cut3 .leaf .leaf))) (.cut2 (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf (.cut1 (.cut2 .leaf (.cut0 .leaf (.cut3 .leaf .leaf))) (.cut2 .leaf (.cut3 .leaf .leaf))))) (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf (.cut1 (.cut2 (.cut0 .leaf .leaf) .leaf) (.cut2 (.cut0 .leaf (.cut3 .leaf .leaf)) .leaf))))))) (.cut3 .leaf (.cut1 (.cut2 .leaf .leaf) (.cut2 (.cut3 .leaf (.cut0 (.cut1 (.cut2 .leaf .leaf) (.cut2 .leaf (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf .leaf)))) .leaf)) (.cut3 .leaf (.cut0 (.cut1 .leaf (.cut2 (.cut3 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)) .leaf)) .leaf)))))) (.cut0 (.cut3 .leaf (.cut1 .leaf .leaf)) .leaf)) .leaf) (.cut2 (.cut2 (.cut0 (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut3 .leaf .leaf) .leaf))) (.cut1 (.cut3 .leaf (.cut2 (.cut0 (.cut3 .leaf (.cut1 (.cut0 .leaf .leaf) .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf))) (.cut0 (.cut3 .leaf (.cut1 (.cut2 (.cut0 (.cut3 .leaf (.cut1 .leaf .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf))) .leaf) .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf))))) (.cut2 .leaf .leaf))) (.cut0 .leaf (.cut3 .leaf (.cut1 .leaf .leaf)))) .leaf)))) (.cut0 (.cut1 (.cut2 (.cut2 (.cut1 (.cut2 .leaf .leaf) .leaf) .leaf) .leaf) (.cut2 .leaf .leaf)) (.cut2 (.cut1 (.cut3 (.cut2 (.cut0 (.cut1 (.cut0 (.cut2 (.cut1 (.cut0 .leaf .leaf) .leaf) .leaf) (.cut2 (.cut1 .leaf .leaf) .leaf)) (.cut2 (.cut0 .leaf (.cut1 (.cut2 .leaf .leaf) .leaf)) (.cut0 .leaf (.cut1 .leaf (.cut2 .leaf .leaf))))) (.cut1 .leaf (.cut2 (.cut0 (.cut2 .leaf (.cut1 .leaf (.cut0 .leaf .leaf))) .leaf) (.cut0 (.cut2 (.cut1 .leaf .leaf) .leaf) .leaf)))) (.cut0 .leaf .leaf)) .leaf) (.cut2 (.cut3 (.cut0 (.cut1 (.cut3 (.cut2 .leaf .leaf) .leaf) .leaf) (.cut1 (.cut3 (.cut2 (.cut0 (.cut3 (.cut1 (.cut0 .leaf .leaf) .leaf) .leaf) .leaf) (.cut0 (.cut1 (.cut2 (.cut0 .leaf .leaf) .leaf) (.cut3 (.cut2 .leaf .leaf) .leaf)) (.cut1 .leaf .leaf))) .leaf) (.cut3 (.cut2 .leaf .leaf) .leaf))) .leaf) (.cut3 (.cut0 (.cut1 .leaf .leaf) (.cut3 (.cut1 .leaf .leaf) .leaf)) .leaf))) .leaf))) (.cut3 (.cut0 .leaf (.cut2 .leaf .leaf)) (.cut0 (.cut2 .leaf .leaf) (.cut2 (.cut2 .leaf .leaf) .leaf))))) (.cut2 (.cut1 (.cut2 (.cut3 .leaf .leaf) (.cut3 (.cut1 (.cut3 .leaf .leaf) .leaf) (.cut1 .leaf .leaf))) (.cut3 .leaf .leaf)) (.cut1 (.cut3 (.cut3 .leaf (.cut2 (.cut1 (.cut2 .leaf .leaf) (.cut2 (.cut3 .leaf (.cut1 .leaf .leaf)) .leaf)) .leaf)) (.cut2 (.cut1 .leaf (.cut2 (.cut1 .leaf .leaf) .leaf)) .leaf)) (.cut3 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)))))

end FormalCuts.Four
end

section -- FormalCuts.Moments
namespace FormalCuts
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def total (A : Finset α) : ℝ :=
  A.card*((A.card : ℝ)-1) * (2:ℝ)^A.card/4

end
end FormalCuts
end

section -- FormalCuts.Aggregate
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α]

def sumCuts (A : Finset α) (f : Finset α → α → α → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, ∑ b ∈ S, ∑ a ∈ A\S, f S b a

def leftDeg (A : Finset α) (I : Finset α → α → α → Prop) (S : Finset α) (b : α) : ℕ :=
  ((A\S).filter (I S b)).card

def rightDeg (I : Finset α → α → α → Prop) (S : Finset α) (a : α) : ℕ :=
  (S.filter (fun b => I S b a)).card

def nonedgeCost (A : Finset α) (I : Finset α → α → α → Prop) (S : Finset α) (b a : α) : ℝ :=
  if I S b a then 0 else cost A.card (leftDeg A I S b) (rightDeg I S a)

def incidences (A : Finset α) (I : Finset α → α → α → Prop) : ℝ :=
  sumCuts A (fun S b a => if I S b a then 1 else 0)

end
end FormalCuts
end

section -- FormalRows.Uniform
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section Mean
variable {Ω ι : Type*} [Fintype Ω]

end Mean

/-- A ranking assigns the distinct positions of a uniform permutation. -/
abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

variable {α : Type*} [Fintype α] [DecidableEq α]

instance rankingNonempty (α : Type*) [Fintype α] : Nonempty (Ranking α) :=
  ⟨Fintype.equivFin α⟩

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Permutation
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def cost (p q : ℕ) : ℚ := 1 / ((p+q).choose p : ℚ)
def mass (p q : ℕ) : ℚ := 1 / (2 : ℚ)^(p+q)

variable {α ι : Type*}

def Crossing (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ P i, x ∈ Q j

variable [Fintype α]

variable [DecidableEq α]

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Fixed
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

structure Board (A : Finset (ZMod N)) : Prop where
  valid : Valid A
  double : ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y

def disp {G : Type*} [AddCommGroup G] (P Q : Finset G) : G := P.val.sum - Q.val.sum

structure Rows (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) : Prop where
  pos : ∀ i ∈ s, P i ⊆ A
  neg : ∀ i ∈ s, Q i ⊆ A
  disj : ∀ i ∈ s, Disjoint (P i) (Q i)
  inj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j

structure Fixed (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Rows A s P Q where
  shift : ∀ i ∈ s, disp (P i) (Q i) = z

end
end Research.Modulus.SignedRows
end

section -- FormalCuts.Exchange
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

open Research.Modulus.SignedRows
variable {P Q U V : Finset G}

def dblStamp (b : G) (U : Finset G) := wordVal U.val + (b+b,2)

structure Exterior (A : Finset G) (b a : G) (U : Finset G) : Prop where
  sub : U ⊆ A
  out_b : b ∉ U
  out_a : a ∉ U

structure ProperRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : Exterior A b a P
  neg : Exterior A b a Q
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q

end
end FormalCuts
end

section -- FormalLayers.Family
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}

abbrev Doubling (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y

structure FullRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : P ⊆ A
  neg : Q ⊆ A
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q

def full (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun i => FullRow A b a i.1 i.2)

def rowType (b a : G) (P Q : Finset G) : ℕ :=
  (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0)

def fullAt (A : Finset G) (b a : G) (t r : ℕ) :=
  (full A b a).filter (fun i => rowType b a i.1 i.2 = t ∧ i.1.card = r)

def fullCount (A : Finset G) (t r : ℕ) : ℕ :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, (fullAt A b a t r).card

def exchangeMass (A : Finset G) (t r : ℕ) : ℝ :=
  (fullCount A t r : ℝ) / (2 * (pairs A.card : ℝ) * 4^r)

end
end FormalLayers
end

section -- FormalCuts.Incidence
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical

variable {G : Type*} [DecidableEq G] {K : Type*} [AddCommMonoid K]

def overPairs (A : Finset G) (f : G → G → K) : K :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, f b a

variable [AddCommGroup G]

variable {M : ℕ} {A S : Finset (ZMod M)} {b a : ZMod M}

end
end FormalCuts
end

section -- FormalCuts.Helpers
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def matched (A : Finset (ZMod M)) (b c : ZMod M) : Prop :=
  ∃ u a : ZMod M, ProperRow A b c {u} {a}

def helpers (A : Finset (ZMod M)) (b a : ZMod M) : Finset (ZMod M) :=
  A.filter (fun u => ∃ c ∈ A.erase b, ProperRow A b c {u} {a})

end
end FormalCuts
end

section -- FormalCuts.Balance
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def helpCount (A : Finset (ZMod M)) (b a : ZMod M) : ℕ :=
  (helpers A b a).card + (helpers A a b).card

end
end FormalCuts
end

section -- FormalRows.Small
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

def small22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card = 2 ∧ (Q i).card = 2)

end
end Research.Modulus.SignedRows
end

section -- FormalExchange.Data
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def step (c b : ZMod M) : ZMod M := b+b-c

def domain (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  A.filter fun b => step c b ∈ A

def triangles (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  (domain A c).filter fun b =>
    step c b ∈ domain A c ∧ step c (step c b) ∈ domain A c ∧
    step c (step c (step c b)) = b ∧ step c b ≠ b

def matchType (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if matched A b a then 0
  else if (fullAt A b a 1 1).Nonempty then 1
  else if (fullAt A b a 2 1).Nonempty then 2 else -1

def helpTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty then -2
  else (helpCount A b a : ℤ)

def classTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ × ℤ :=
  (matchType A b a,helpTag A b a)

def ordered (A : Finset (ZMod M)) : Finset (ZMod M × ZMod M) :=
  (A ×ˢ A).filter fun i => i.2 ≠ i.1

def classPairs (A : Finset (ZMod M)) (m j : ℤ) : Finset (ZMod M × ZMod M) :=
  (ordered A).filter fun i => classTag A i.1 i.2 = (m,j)

def classP (A : Finset (ZMod M)) (m j : ℤ) : ℝ :=
  (classPairs A m j).card / (2 * (pairs A.card : ℝ))

def classMass (A : Finset (ZMod M)) (m j : ℤ) (t r : ℕ) : ℝ :=
  if 2 ≤ r then
    (∑ i ∈ classPairs A m j, ((fullAt A i.1 i.2 t r).card : ℝ)) /
      (2 * (pairs A.card : ℝ) * 4^r)
  else 0

def triFreq [NeZero M] (A : Finset (ZMod M)) : ℝ :=
  (∑ c : ZMod M, if (domain A c).card = 5 then ((triangles A c).card : ℝ) else 0) /
    (pairs A.card : ℝ)

def profile [NeZero M] (A : Finset (ZMod M)) : Var → ℝ
  | .p m j => classP A m j
  | .mass m j t r => classMass A m j t r
  | .tri => triFreq A
  | .exchange t r => exchangeMass A t r
  | _ => 0

end
end FormalExchange
end

section -- FormalExchange.Full
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Inventory (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

def higher (A : Finset (ZMod M)) (b a : ZMod M) : Finset (Inventory M) :=
  (full A b a).filter fun i => 2 ≤ i.1.card

end
end FormalExchange
end

section -- FormalExchange.Arrows
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def center (b a : ZMod M) := b+b-a

@[simp] lemma step_center (b a : ZMod M) : step (center b a) b = a := by
  unfold step center; abel

@[simp] lemma center_step (c b : ZMod M) : center b (step c b) = c := by
  unfold center step; abel

end
end FormalExchange
end

section -- FormalReduction.Projection
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

end FullFiber

section Cyclic

variable {N m : ℕ}

/-- Injectivity of doubling is needed only on the occupied labels. -/
def DoubleInj {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Set.InjOn (fun x : ZMod N => x+x) ↑A

end Cyclic
end Research.Modulus
end

section -- FormalReduction.Affine
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

/-- Affine equivalence, oriented from the first board to the second. -/
def AffineEquivalent {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u v : ZMod N), IsUnit u ∧ A.image (fun x => u*x+v) = B

end Research.Modulus
end

section -- FormalCenters.Basic
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def shift (A : Finset (ZMod M)) (c : ZMod M) := A.image fun x => x-c

def starts (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c

def ends (A : Finset (ZMod M)) (c : ZMod M) :=
  (starts A c).image (step c)

def isolated (A : Finset (ZMod M)) (c : ZMod M) :=
  domain A c \ (starts A c ∪ ends A c)

def NoFour (A : Finset (ZMod M)) : Prop :=
  ∀ c b, b ∈ domain A c → step c b ∈ domain A c →
    step c (step c b) ∈ domain A c →
    ¬ [b,step c b,step c (step c b),step c (step c (step c b))].Nodup

def Short (A : Finset (ZMod M)) (c : ZMod M) : Prop :=
  ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c

end
end FormalCenters
end

section -- FormalCenters.Anchors
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {z : ZMod M}

structure Anchor (A : Finset (ZMod M)) (g : ZMod M) : Prop where
  out : (0 : ZMod M) ∉ A
  one : g ∈ A
  two : 2*g ∈ A
  four : 4*g ∉ A
  nz : 4*g ≠ 0

def exterior (A : Finset (ZMod M)) (g : ZMod M) := (A.erase g).erase (2*g)

lemma mem_ext : x ∈ exterior A g ↔ x ≠ 2*g ∧ x ≠ g ∧ x ∈ A := by
  rw [exterior,mem_erase,mem_erase]

@[simp] lemma anchor_not_ext (A : Finset (ZMod M)) (g : ZMod M) : g ∉ exterior A g :=
  fun h => (mem_ext.mp h).2.1 rfl

@[simp] lemma double_not_ext (A : Finset (ZMod M)) (g : ZMod M) : 2*g ∉ exterior A g :=
  fun h => (mem_ext.mp h).1 rfl

end
end FormalCenters
end

section -- FormalReduction.Payment
namespace Research.Modulus
open Finset

namespace Path

abbrev Step := ℤ × ℤ

/-- The minimum uses all possible eights, then the low three bits. -/
def Pay (v t : ℤ) : Prop :=
  0 ≤ t ∧ t ≤ v ∧ v/8 + v%2 + (v/2)%2 + (v/4)%2 ≤ t

instance (v t : ℤ) : Decidable (Pay v t) := by unfold Pay; infer_instance

/-- The displacement in the unadjusted exterior sum. -/
def value (a : Step) := a.1 + a.2

def Test (a b : Step) : Prop := Pay (15 + value a - value b) (4 + a.2 - b.2)

instance (a b : Step) : Decidable (Test a b) := by unfold Test; infer_instance

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

end Path
end Research.Modulus
end

section -- FormalCenters.Rules
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T P' Q' : Finset (ZMod M)} {m k n l : ℕ}

structure Rule (A : Finset (ZMod M)) (g : ZMod M) (m k : ℕ)
    (P Q : Finset (ZMod M)) : Prop where
  src : P ⊆ exterior A g
  dst : Q ⊆ exterior A g
  size : m + P.card = k + Q.card
  diff : Q.val.sum - P.val.sum = (2*(m:ℤ) - k) • g

end
end FormalCenters
end

section -- FormalCenters.Measures
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T : Finset (ZMod M)} {s t : Finset (Inventory M)}
variable {i : Inventory M} {w : Inventory M → ℚ}

def measure (s : Finset (Inventory M)) (w : Inventory M → ℚ) :=
  ∑ i ∈ s, w i * mass i.1.card i.2.card

end
end FormalCenters
end

section -- FormalRows.Cube
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def trim (C : Finset α) (P : ι → Finset α) (i : ι) := P i \ C

abbrev Matches (C T P Q : Finset α) : Prop := P ∩ C ⊆ T ∧ Disjoint Q T

def chosen (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : Finset ι :=
  s.filter (fun i => Matches C T (P i) (Q i))

def total (s : Finset ι) (P Q : ι → Finset α) : ℚ := ∑ i ∈ s, mass (P i).card (Q i).card

variable {s t : Finset ι} {P Q : ι → Finset α} {C T D : Finset α} {i : ι}

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}

end
end
end Research.Modulus.SignedRows
end

section -- FormalCenters.Family
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

abbrev Tags := ℕ → ℕ → Prop
variable {tags : Tags} {i : Inventory M} {m k : ℕ} {T : Finset (ZMod M)}

def family (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) : Finset (Inventory M) :=
  ((exterior A g).powerset ×ˢ (exterior A g).powerset).filter fun i =>
    Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2

def band (m k : ℕ) : Tags := fun a b => a = m ∧ b = k

end
end FormalCenters
end

section -- FormalExchange.Classes
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def SixBound (A : Finset (ZMod M)) : Prop := ∀ c, (domain A c).card ≤ 6

end
end FormalExchange
end

end Renneson


