-- Prove2me | Definitions.hex_d9.hex_7f.Def_SensitivityUnaryCertificate2144
-- name    : SensitivityUnaryCertificate2144
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-11-29T10:44:06.252319+00:00
-- url     : https://prove2.me/theorems/d97f806d-742c-5d01-a37b-2d83e3ddb735
-- title:
--   Unary profile certificate for the 2.144 separation
-- statement:
--   These definitions specify the executable finite checks for the two unary stages of the ten-stage block sensitivity construction. The checks use the shared rank-profile tables and bound both directions of a one-bit transition.
-- source:
--   Ten-stage elementary profile certificate for a separation exponent of 2.144.

import Definitions.hex_80.hex_fd.Def_SensitivityPairedCertificate2144
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Lean214.Graph144
open Lean214.Numeric

def paleyMoment (k : Nat) : Nat :=
  match k with
  | 0 => 2659
  | 1 => 1329
  | 2 => 664
  | _ => 344

def paleyCycleCap : Nat := 1352

def momentCap (h q k : Nat) : Nat :=
  if k ≤ h-q then h.choose k * paleyMoment k / (h-q).choose k else 2659

def directCap (h q : Nat) : Nat :=
  min (2659-h) (min (momentCap h q 1) (min (momentCap h q 2) (momentCap h q 3)))

def paleyCap : Nat → Nat → Nat
  | 0, q => directCap 0 q
  | h+1, q => min (directCap (h+1) q) (paleyCap h q)

end Lean214.Graph144

namespace Lean214.Unary144
open Lean214.Numeric

structure Spec where
  soft : Nat
  hard : Nat
  quota : Nat
  target : Nat → Nat

end Lean214.Unary144

namespace Lean214.Unary144
open Lean214.Numeric

def intervalEntry (k : Nat) (table : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if 0 < i ∧ i ≤ j ∧ j ≤ k then table (i - 1) (j - 1) else 0

def lossCutoff (weak : Spec) (r b : Nat) : Nat :=
  if b = weak.quota ∨ r < weak.target (b+1) then weak.soft else weak.hard

def lossFee (k D : Nat) (up down : Nat → Nat → Nat) (weak strong : Spec)
    (r m b : Nat) : Nat :=
  let cutoff := lossCutoff weak r b
  intervalEntry k down (weak.target b) r +
    (D-m) * intervalEntry k up strong.soft cutoff +
    (m-b) * intervalEntry k up (min weak.soft strong.hard) cutoff +
    b * intervalEntry k up strong.hard weak.hard

def lossState (weak strong : Spec) (r m b : Nat) : Prop :=
  strong.target m ≤ r ∧ (strong.soft = strong.hard → m = 0) ∧
    weak.target b ≤ r ∧ b ≤ m ∧ (strong.soft = weak.soft → b = m) ∧
    (strong.hard ≤ weak.soft → b = 0)

instance {a b : Spec} {r m c : Nat} : Decidable (lossState a b r m c) := by
  unfold lossState
  infer_instance

def lossRaw (k D : Nat) (up down : Nat → Nat → Nat) (weak strong : Spec) : Nat :=
  (Finset.univ : Finset (Fin k)).sup fun r =>
    (Finset.univ : Finset (Fin (strong.quota+1))).sup fun m =>
      (Finset.univ : Finset (Fin (weak.quota+1))).sup fun b =>
        if lossState weak strong (r.val+1) m b then
          lossFee k D up down weak strong (r.val+1) m b
        else 0

def lossIntervals {ko : Nat} (i j : Fin ko) : Finset (Fin ko × Fin ko) :=
  Finset.univ.filter fun p => i ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ j

end Lean214.Unary144

namespace Lean214.Numeric144
open Lean214.Numeric

def unarySpecs (i : Fin 10) : Unary144.Spec :=
  let e := unaryEntries i
  ⟨e.soft, e.hard, e.quota, fun d => e.targets.getD d 11⟩

def unaryRise (t r target : Nat) : Nat := up t r (target - 1)

def unaryDrop (t threshold r : Nat) : Nat := Unary144.intervalEntry 10 (down t) threshold r

def unaryTail (t threshold base : Nat) : Nat :=
  maxN (11 - base) fun off => unaryDrop t threshold (base + off)

def ordinaryLow (t : Nat) (a c : Unary144.Spec) : Nat :=
  maxN (min (a.target 0) (c.target 0)) fun r =>
    if r < c.soft then unaryRise t r (c.target 0) else 0

def ordinaryHigh (t : Nat) (a c : Unary144.Spec) : Nat :=
  maxN (min (a.target 0) (c.target 0)) fun r =>
    if c.soft ≤ r then unaryRise t r (c.target 0) else 0

def ordinaryMarked (t : Nat) (a c : Unary144.Spec) : Nat :=
  maxN (min (a.target 0) (c.target 0)) fun r =>
    let fee := unaryRise t r (c.target 0)
    if c.soft ≤ r ∧ fee ≠ 0 then
      fee + (if a.soft ≤ r then unaryDrop t c.soft r else 0)
    else 0

def ordinaryExternal (t : Nat) (a c : Unary144.Spec) : Nat := unaryTail t c.soft a.soft

def ordinaryInternal (t : Nat) (a c : Unary144.Spec) : Nat :=
  unaryTail t c.soft (max a.soft (c.target 0))

def ordinaryCap (q m u e : Nat) : Nat :=
  let cap := Graph144.paleyCap (m+u+e) q
  if q = 1 ∧ m = 0 ∧ u = 3 ∧ e = 0 then min cap Graph144.paleyCycleCap else cap

def OrdinaryFeasible (q Q high m u e : Nat) : Prop :=
  m ≤ 2*Q+3 ∧ (q ≠ Q → m = 0) ∧ u ≤ 2*Q+1 ∧ (high = 0 → u = 0) ∧
  m.choose 2 ≤ m*(Q+1) ∧ (m+u).choose 2+e ≤ m*(Q+1)+u*Q ∧
  e ≤ m*(Q+1)-m.choose 2 ∧ m*(Q+1)-m.choose 2 ≤ m*(u+e)

instance (q Q high m u e : Nat) : Decidable (OrdinaryFeasible q Q high m u e) := by
  unfold OrdinaryFeasible
  infer_instance

def ordinaryState (t : Nat) (a c : Unary144.Spec) (m u e : Nat) : Nat :=
  let tr := m.choose 2
  let remaining := m*(c.quota+1)-tr
  let high := ordinaryHigh t a c
  ordinaryCap c.quota m u e * ordinaryLow t a c + u*high +
    min u (remaining-e)*(ordinaryMarked t a c-high) +
    min m tr * ordinaryInternal t a c + e*ordinaryExternal t a c

def ordinaryRaw (t : Nat) (a c : Unary144.Spec) : Nat :=
  let Q := c.quota
  let high := ordinaryHigh t a c
  maxN (2*Q+4) fun m => maxN (2*Q+2) fun u =>
    maxN (m*(Q+1)-m.choose 2+1) fun e =>
      if OrdinaryFeasible a.quota Q high m u e then ordinaryState t a c m u e else 0

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

def warmHard (c : Unary144.Spec) (d b0 b1 : Nat) : Nat :=
  (if 0 < d ∧ c.hard ≤ b0 then 1 else 0) + (if 1 < d ∧ c.hard ≤ b1 then 1 else 0)

def warmOwnTarget (c : Unary144.Spec) (r d z : Nat) : Nat :=
  if z = 0 ∧ d ≤ c.quota ∧ r < c.target d then c.target d else 0

def warmGuardCutoff (c : Unary144.Spec) (r d z b : Nat) : Nat :=
  if 0 < d ∧ z = (if c.hard ≤ b then 1 else 0) then
    if z = 1 ∧ d ≤ c.quota ∧ c.target d ≤ r then c.hard
    else if c.target (d-1) ≤ r then c.soft else 0
  else 0

structure WarmState where
  own : Nat
  cut0 : Nat
  cut1 : Nat
  hardCount : Nat
  live : Bool
  deriving Inhabited

def warmState (t : Nat) (a c : Unary144.Spec) (r d b0 b1 : Nat) : WarmState :=
  let z := warmHard c d b0 b1
  let b : Nat := (if 0 < d ∧ a.soft ≤ b0 then 1 else 0) + (if 1 < d ∧ a.soft ≤ b1 then 1 else 0)
  let old : Prop := warmHard a d b0 b1 = 0 ∧ b ≤ a.quota ∧ a.target b ≤ r
  let target := warmOwnTarget c r d z
  let own := if target = 0 then 0 else unaryRise t r target
  let cut0 := if 0 < d then warmGuardCutoff c r d z b0 else 0
  let cut1 := if 1 < d then warmGuardCutoff c r d z b1 else 0
  let usable : Prop := d ≤ c.quota+1 ∧ z ≤ 1 ∧
    (if 0 < d then c.soft ≤ b0 else b0 = 0) ∧ (if 1 < d then c.soft ≤ b1 else b1 = 0) ∧
    ¬ old ∧ (own ≠ 0 ∨ cut0 ≠ 0 ∨ cut1 ≠ 0)
  ⟨own, cut0, cut1, z, decide usable⟩

structure WarmSummary where
  low : Nat
  middle : Nat
  external : Nat
  noHard : Nat → Option Nat
  oneHard : Nat → Bool
  donorCutoff : Nat → Nat

def zeroWarmSummary : WarmSummary := ⟨0, 0, 0, fun _ => none, fun _ => false, fun _ => 0⟩

def warmStateBill (t b0 b1 : Nat) (v : WarmState) : Nat :=
  v.own + unaryDrop t v.cut0 b0 + unaryDrop t v.cut1 b1

def WarmSummary.Bounds (w : WarmSummary) (t : Nat) (c : Unary144.Spec)
    (r b0 b1 : Nat) (v : WarmState) : Prop :=
  (r < c.soft → v.cut0 = 0 ∧ v.cut1 = 0 ∧ v.own ≤ w.low) ∧
  (c.soft ≤ r → r < c.hard → v.cut0 = 0 ∧ v.cut1 = 0 ∧ v.own ≤ w.middle) ∧
  (c.hard ≤ r → v.hardCount = 0 → ∃ n ∈ w.noHard r, warmStateBill t b0 b1 v ≤ n) ∧
  (c.hard ≤ r → v.hardCount = 1 → w.oneHard r = true ∧ warmStateBill t b0 b1 v ≤ w.external) ∧
  (v.hardCount = 1 → v.cut0 ≤ w.donorCutoff b0 ∧ v.cut1 ≤ w.donorCutoff b1)

instance (w : WarmSummary) (t : Nat) (c : Unary144.Spec) (r b0 b1 : Nat) (v : WarmState) :
    Decidable (w.Bounds t c r b0 b1 v) := by
  unfold WarmSummary.Bounds
  infer_instance

def warmOK (t : Nat) (a c : Unary144.Spec) (w : WarmSummary) : Bool :=
  (allN 11 fun r => w.donorCutoff r ≤ r) &&
    allN 11 fun r => allN 3 fun d => allN 11 fun b0 => allN 11 fun b1 =>
      let v := warmState t a c r d b0 b1
      !v.live || decide (w.Bounds t c r b0 b1 v)

def warmMidCap (Q heads : Nat) : Nat :=
  maxN (2*Q+2) fun n =>
    if (n+heads).choose 2 ≤ Q*n+(Q+1)*heads then n else 0

def warmLowerBill (w : WarmSummary) (Q heads donors : Nat) : Nat :=
  let cap := Graph144.paleyCap (heads+donors) 0
  cap*w.low + min (warmMidCap Q heads) cap*(w.middle-w.low)

def warmStandalone (w : WarmSummary) : Nat := maxN 11 (fun r => (w.noHard r).getD 0)

def warmPaired (t : Nat) (w : WarmSummary) : Nat := maxN 11 fun r =>
  match w.noHard r with
  | none => 0
  | some fee => fee + unaryDrop t (w.donorCutoff r) r

def warmInternal (t : Nat) (w : WarmSummary) : Nat := maxN 11 fun r =>
  if w.oneHard r then unaryDrop t (w.donorCutoff r) r else 0

def hasWarmP (w : WarmSummary) : Bool := (List.range 11).any fun r => (w.noHard r).isSome

def hasWarmG (w : WarmSummary) : Bool := (List.range 11).any w.oneHard

def warmRaw (t Q : Nat) (w : WarmSummary) : Nat :=
  let lo := warmLowerBill w Q
  let p0 := warmStandalone w
  let p1 := warmPaired t w
  let int := warmInternal t w
  let ext := w.external
  let P := hasWarmP w
  let G := hasWarmG w
  max (lo 0 0) (max (if P then lo 1 0+p0 else 0)
    (if G then max (lo 1 1+ext) (max (lo 2 1+ext+int)
      (max (lo 3 0+3*int) (if P then lo 2 0+p1 else 0))) else 0))

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

def unaryGainBound (t a c : Nat) : Nat :=
  match 100*t+10*a+c with
  | 0 => 2210455268845379099326955
  | 1 => 877855035422335197782
  | 5 => 95526300735314002198
  | 6 => 94642646291013902956
  | 11 => 379065645061018912047598
  | 12 => 4249109400933681967004
  | 22 => 227772435906634196648614
  | 23 => 2557455144831446679934
  | 33 => 114222271141061776721534
  | 34 => 1142462234981154565388
  | 35 => 751592419119077334010
  | 36 => 95899527280258708540
  | 37 => 94642646291013902956
  | 44 => 38111946984614334663482
  | 45 => 38011210377964123349894
  | 55 => 75766574708208250418558
  | 56 => 106385546204189985944
  | 66 => 37799514442174630321831
  | 67 => 805034993560078951083
  | 77 => 37787599051012058044096
  | 88 => 75519132598931040557290
  | 89 => 1534927433514074045209
  | 99 => 37775683659849485766361
  | 500 => 670357780139076523854092621044544
  | 501 => 266224318979926560729469070159
  | 505 => 28969958430335927223722115343
  | 506 => 28701975342365757080455081885
  | 511 => 114958035073294984555208533501471
  | 512 => 1288613977556526951551307813443
  | 522 => 69075823719316919390788637218269
  | 523 => 775591338214741376936671544590
  | 533 => 34639825644927954856142694007280
  | 534 => 346470909969299712773819811575
  | 535 => 227933057390494452735368678653
  | 536 => 29083145399924247495461181775
  | 537 => 28701975342365757080455081885
  | 544 => 11558089200901658104472152529208
  | 545 => 11527539128873058708139710714996
  | 555 => 22977488638328433835680573963578
  | 556 => 32263208643086684050152580088
  | 566 => 11463338774306420066001541999921
  | 567 => 244140418053580893408886905606
  | 577 => 11459725231467264811251966661918
  | 588 => 22902447655244329429293679234494
  | 589 => 465492591218964703943337994404
  | 599 => 11456111688628109556502391323915
  | _ => 0

def unaryLossBound (t a c : Nat) : Nat :=
  match 100*t+10*a+c with
  | 0 => 991564295471360994840979
  | 1 => 230571922676067605316
  | 11 => 1066847723845585174368496
  | 12 => 112331387215666348407298
  | 22 => 1067567570253300045277969
  | 23 => 112331387215666348407298
  | 33 => 1068287416661014916187442
  | 34 => 112331387215666348407298
  | 36 => 6371423662204260506159
  | 44 => 1069007263068729787096915
  | 45 => 112845703152066268691659
  | 55 => 3164451023414401185560490
  | 56 => 6885739598604180790520
  | 66 => 3165938119798024532306638
  | 67 => 161855059133247445076905
  | 77 => 6566696183147999094834743
  | 78 => 496900553399992746228312
  | 79 => 492582893934215283782037
  | 88 => 11274151400362736286375456
  | 89 => 1428588612959380882531069
  | 99 => 11277244317047514229005535
  | 500 => 300708570014783003392824631827788
  | 501 => 69924815764385519472307189076
  | 511 => 323539536396404844680307698497816
  | 512 => 34066383263633096113122281599576
  | 522 => 323757841941753842982394565328056
  | 523 => 34066383263633096113122281599576
  | 533 => 323976147487102841284481432158296
  | 534 => 34066383263633096113122281599576
  | 536 => 1932241520017528341306620452016
  | 544 => 324194453032451839586568298988536
  | 545 => 34222358225484798795707957223064
  | 555 => 959673058079548939350583387019376
  | 556 => 2088216481869231023892296075504
  | 566 => 960124045099836889452971581713020
  | 567 => 49085270090640288816674417118215
  | 577 => 1991461188854805506502915688092833
  | 578 => 150693454029661054903047062186405
  | 579 => 149384051087283736454836982958629
  | 588 => 3419076243136195562606342210776437
  | 589 => 433243533038186202585974561114069
  | 599 => 3420014222202218569490641286345675
  | _ => 0

def warmEntries (code : Nat) : Nat × Nat × Nat × Array Nat × Array Bool × Array Nat :=
  match code with
  | 5 => (35593323163224484, 330144804596590898, 0, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 6 => (35593323163224484, 0, 0, #[0, 0, 0, 0, 330144804596590899, 0, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 34 => (330144804596590898, 0, 0, #[0, 0, 0, 0, 0, 330144804596590899, 703699789672285261947, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 35 => (35593323163224484, 330144804596590898, 0, #[0, 0, 0, 0, 0, 330144804596590899, 703699789672285261947, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 36 => (35593323163224484, 0, 0, #[0, 0, 0, 0, 330144804596590899, 330144804596590899, 48596000796333369305, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 37 => (35593323163224484, 0, 0, #[0, 0, 35593323163224485, 35593323163224485, 330144804596590899, 330144804596590899, 12574429410336582276, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 44 => (330144804596590898, 0, 37767805249157039789254, #[0, 0, 0, 0, 0, 330144804596590899, 703699789672285261947, 0, 0, 0, 0], #[false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5])
  | 45 => (35593323163224484, 330144804596590898, 37767805249157039789254, #[0, 0, 0, 0, 0, 330144804596590899, 703699789672285261947, 0, 0, 0, 0], #[false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5])
  | 55 => (35593323163224484, 330144804596590898, 37767805249157039789254, #[0, 0, 0, 0, 0, 330144804596590899, 703699789672285261947, 38459365624549806342224, 75511779715988935023039, 75511779715988935023039, 75511779715988935023039], #[false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5])
  | 56 => (35593323163224484, 0, 31517969425921046645, #[0, 0, 0, 0, 330144804596590899, 330144804596590899, 48596000796333369305, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, true, true, true], #[0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4])
  | 66 => (35593323163224484, 0, 37755889857994467511519, #[0, 0, 0, 0, 330144804596590899, 330144804596590899, 48596000796333369305, 703475766555338830705, 0, 0, 0], #[false, false, false, false, false, false, false, false, true, true, true], #[0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4])
  | 67 => (35593323163224484, 0, 761410409379916140771, #[0, 0, 35593323163224485, 35593323163224485, 330144804596590899, 330144804596590899, 12574429410336582276, 12574429410336582276, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true], #[0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2])
  | 77 => (35593323163224484, 0, 37743974466831895233784, #[0, 0, 35593323163224485, 35593323163224485, 330144804596590899, 330144804596590899, 12574429410336582276, 12574429410336582276, 703251743438392399464, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true], #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2])
  | 88 => (35593323163224484, 35593323163224484, 37743974466831895233784, #[0, 0, 35593323163224485, 35593323163224485, 330144804596590899, 330144804596590899, 12574429410336582276, 12574429410336582276, 25013378592371146879, 655862475913521523370, 75464118151338645912099], #[false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2])
  | 89 => (35593323163224484, 0, 1491302849333911234897, #[0, 35593323163224485, 35593323163224485, 35593323163224485, 330144804596590899, 330144804596590899, 12574429410336582276, 12574429410336582276, 25013378592371146879, 655862475913521523370, 0], #[false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 99 => (35593323163224484, 0, 37732059075669322956049, #[0, 35593323163224485, 35593323163224485, 35593323163224485, 330144804596590899, 330144804596590899, 12574429410336582276, 12574429410336582276, 25013378592371146879, 655862475913521523370, 0], #[false, false, false, false, false, false, false, false, false, false, true], #[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 505 => (10794274291976591606038015, 100121970282033306028382501, 0, #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 506 => (10794274291976591606038015, 0, 0, #[0, 0, 0, 0, 100121970282033306028382502, 0, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 534 => (100121970282033306028382501, 0, 0, #[0, 0, 0, 0, 0, 100121970282033306028382502, 213408811464477449062099467747, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 535 => (10794274291976591606038015, 100121970282033306028382501, 0, #[0, 0, 0, 0, 0, 100121970282033306028382502, 213408811464477449062099467747, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 536 => (10794274291976591606038015, 0, 0, #[0, 0, 0, 0, 100121970282033306028382502, 100121970282033306028382502, 14737554865887357251036659841, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 537 => (10794274291976591606038015, 0, 0, #[0, 0, 10794274291976591606038016, 10794274291976591606038016, 100121970282033306028382502, 100121970282033306028382502, 3813407287393425499941200877, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 544 => (100121970282033306028382501, 0, 11453722427360253127726081759788, #[0, 0, 0, 0, 0, 100121970282033306028382502, 213408811464477449062099467747, 0, 0, 0, 0], #[false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5])
  | 545 => (10794274291976591606038015, 100121970282033306028382501, 11453722427360253127726081759788, #[0, 0, 0, 0, 0, 100121970282033306028382502, 213408811464477449062099467747, 0, 0, 0, 0], #[false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5])
  | 555 => (10794274291976591606038015, 100121970282033306028382501, 11453722427360253127726081759788, #[0, 0, 0, 0, 0, 100121970282033306028382502, 213408811464477449062099467747, 11663449757202443418239911148241, 22900217769042195745953012843571, 22900217769042195745953012843571, 22900217769042195745953012843571], #[false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5])
  | 556 => (10794274291976591606038015, 0, 9558355102874889849400238672, #[0, 0, 0, 0, 100121970282033306028382502, 100121970282033306028382502, 14737554865887357251036659841, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, true, true, true], #[0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4])
  | 566 => (10794274291976591606038015, 0, 11450108884521097872976506421785, #[0, 0, 0, 0, 100121970282033306028382502, 100121970282033306028382502, 14737554865887357251036659841, 213340872681345545263404726456, 0, 0, 0], #[false, false, false, false, false, false, false, false, true, true, true], #[0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4])
  | 567 => (10794274291976591606038015, 0, 230910528268258700383851327470, #[0, 0, 10794274291976591606038016, 10794274291976591606038016, 100121970282033306028382502, 100121970282033306028382502, 3813407287393425499941200877, 3813407287393425499941200877, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true], #[0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2])
  | 577 => (10794274291976591606038015, 0, 11446495341681942618226931083782, #[0, 0, 10794274291976591606038016, 10794274291976591606038016, 100121970282033306028382502, 100121970282033306028382502, 3813407287393425499941200877, 3813407287393425499941200877, 213272933898213641464709985165, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true], #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2])
  | 588 => (10794274291976591606038015, 10794274291976591606038015, 11446495341681942618226931083782, #[0, 0, 10794274291976591606038016, 10794274291976591606038016, 100121970282033306028382502, 100121970282033306028382502, 3813407287393425499941200877, 3813407287393425499941200877, 7585727916134073960449551264, 198901341215575171084841026720, 22885763597685574726954711491559], #[false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2])
  | 589 => (10794274291976591606038015, 0, 452262701433642510918302416268, #[0, 10794274291976591606038016, 10794274291976591606038016, 10794274291976591606038016, 100121970282033306028382502, 100121970282033306028382502, 3813407287393425499941200877, 3813407287393425499941200877, 7585727916134073960449551264, 198901341215575171084841026720, 0], #[false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 599 => (10794274291976591606038015, 0, 11442881798842787363477355745779, #[0, 10794274291976591606038016, 10794274291976591606038016, 10794274291976591606038016, 100121970282033306028382502, 100121970282033306028382502, 3813407287393425499941200877, 3813407287393425499941200877, 7585727916134073960449551264, 198901341215575171084841026720, 0], #[false, false, false, false, false, false, false, false, false, false, true], #[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | _ => (0,0,0,#[],#[],#[])

def warmSummary (t a c : Nat) : WarmSummary :=
  let (low,mid,ext,Nh,Gh,donor) := warmEntries (100*t+10*a+c)
  ⟨low, mid, ext, fun r => let n := Nh.getD r 0; if n = 0 then none else some (n-1),
    fun r => Gh.getD r false, fun r => donor.getD r 0⟩

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

def unaryWeak (code : Nat) : Fin 10 := ⟨(code/10)%10, Nat.mod_lt _ (by decide)⟩

def unaryStrong (code : Nat) : Fin 10 := ⟨code%10, Nat.mod_lt _ (by decide)⟩

def unaryGainCert (t code : Nat) : Prop :=
  let a := unaryWeak code
  let c := unaryStrong code
  let A := unarySpecs a
  let C := unarySpecs c
  if C.hard = 11 then ordinaryRaw t A C ≤ unaryGainBound t a c else
    let w := warmSummary t a c
    warmOK t A C w = true ∧ warmRaw t C.quota w ≤ unaryGainBound t a c

instance (t code : Nat) : Decidable (unaryGainCert t code) := by
  unfold unaryGainCert
  infer_instance

def unaryLossCert (t code : Nat) : Prop :=
  let a := unaryWeak code
  let c := unaryStrong code
  Unary144.lossRaw 10 paleyDegree (up t) (down t) (unarySpecs a) (unarySpecs c) ≤
    unaryLossBound t a c

instance (t code : Nat) : Decidable (unaryLossCert t code) := by
  unfold unaryLossCert
  infer_instance

def gainCodes : Nat → List Nat
  | 0 => [0, 1, 5, 6, 11, 12, 22, 23, 33, 34, 35, 36, 37, 44, 45, 55, 56, 66, 67, 77, 88, 89, 99]
  | 5 => [0, 1, 5, 6, 11, 12, 22, 23, 33, 34, 35, 36, 37, 44, 45, 55, 56, 66, 67, 77, 88, 89, 99]
  | _ => []

def lossCodes : Nat → List Nat
  | 0 => [0, 1, 11, 12, 22, 23, 33, 34, 36, 44, 45, 55, 56, 66, 67, 77, 78, 79, 88, 89, 99]
  | 5 => [0, 1, 11, 12, 22, 23, 33, 34, 36, 44, 45, 55, 56, 66, 67, 77, 78, 79, 88, 89, 99]
  | _ => []

def unaryWitnessOK (t : Nat) (i j : Fin 10) : Prop :=
  let g := gainWitness t i j
  let l := lossWitness t i j
  let ga := unaryWeak g
  let gc := unaryStrong g
  let la := unaryWeak l
  let lc := unaryStrong l
  i ≤ ga ∧ ga ≤ gc ∧ gc ≤ j ∧ g ∈ gainCodes t ∧
    unaryGainBound t ga gc ≤ up (t+1) i j ∧
  i ≤ la ∧ la ≤ lc ∧ lc ≤ j ∧ l ∈ lossCodes t ∧
    unaryLossBound t la lc ≤ down (t+1) i j

instance (t : Nat) (i j : Fin 10) : Decidable (unaryWitnessOK t i j) := by
  unfold unaryWitnessOK
  infer_instance

end Lean214.Numeric144

namespace Lean214.Numeric144

def unaryNumericsOK (t : Nat) : Prop :=
  (∀ code ∈ gainCodes t, unaryGainCert t code) ∧
    (∀ code ∈ lossCodes t, unaryLossCert t code) ∧
    (∀ i j : Fin 10, i ≤ j → unaryWitnessOK t i j)

end Lean214.Numeric144


