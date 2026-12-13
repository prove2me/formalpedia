-- Prove2me | Definitions.hex_c5.hex_90.Def_BBBBlank
-- name    : BBBBlank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:27:37.690557+00:00
-- url     : https://prove2.me/theorems/c59011a1-fe53-5f1c-ad55-cdfd95ff84dc
-- title:
--   B module BB.Blank
-- statement:
--   Busy Beaver startup certificate: from a blank tape, the packed 191-state machine reaches the complete PC 22 frame (including unary registers, padding and finite right tail) in 15,940 physical transitions, and the finite window replay identities for the 3,379 live source sites check by kernel reduction. This is a finite simulation certificate only; the implication N_ZFC <= 191 rests on the arithmetic-soundness assumption, kept explicit and not asserted here. mvp593/math busy-beaver-zfc (ZF191, reduction of Chang's ZF192).
-- source:
--   mvp593/math busy-beaver-zfc/zf191 kernel (Apache-2.0). Retargeted Lean 4.37.0-rc1 -> v4.33.1 (Mathlib 0df444a); decide proofs unchanged.

import Definitions.hex_4c.hex_c7.Def_BBBTable

namespace Replay191
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- Left and right tape halves are binary numerals with their nearest cells
    in their low bits. The right half includes the scanned cell. -/
structure Config where
  q : Nat
  head : Int
  left : Nat
  right : Nat
  deriving DecidableEq

def literalStep (c : Config) : Config :=
  if c.q ≥ 191 then c else
  let a := (t >>> (12*(2*c.q+c.right%2))) % 4096
  if a/2 % 2 = 1 then
    ⟨a/4, c.head+1, 2*c.left+a%2, c.right/2⟩
  else
    ⟨a/4, c.head-1, c.left/2, 4*(c.right/2)+2*(a%2)+c.left%2⟩

def runBlankSteps : Nat → Config → Config
  | 0, c => c
  | n+1, c => runBlankSteps n (literalStep c)

theorem steps_add (n k : Nat) (c : Config) :
    runBlankSteps (n+k) c = runBlankSteps k (runBlankSteps n c) := by
  induction n generalizing c with
  | zero => simp [runBlankSteps]
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (literalStep c)

def start0 : Config := ⟨0, 0, 0, 0⟩
def start500 : Config := ⟨127, -4, 81067795, 15⟩
theorem from0 : runBlankSteps 500 start0 = start500 := by decide
theorem through500 : runBlankSteps 500 start0 = start500 := by
  exact from0
def start1000 : Config := ⟨105, -48, 1, 277678001882010⟩
theorem from500 : runBlankSteps 500 start500 = start1000 := by decide
theorem through1000 : runBlankSteps 1000 start0 = start1000 := by
  rw [show 1000 = 500 + 500 from rfl, steps_add, through500, from500]
def start1500 : Config := ⟨59, -48, 298, 277678001827738⟩
theorem from1000 : runBlankSteps 500 start1000 = start1500 := by decide
theorem through1500 : runBlankSteps 1500 start0 = start1500 := by
  rw [show 1500 = 1000 + 500 from rfl, steps_add, through1000, from1000]
def start2000 : Config := ⟨136, -30, 447401976, 1059257514⟩
theorem from1500 : runBlankSteps 500 start1500 = start2000 := by decide
theorem through2000 : runBlankSteps 2000 start0 = start2000 := by
  rw [show 2000 = 1500 + 500 from rfl, steps_add, through1500, from1500]
def start2500 : Config := ⟨95, -66, 1, 72791622107934408362⟩
theorem from2000 : runBlankSteps 500 start2000 = start2500 := by decide
theorem through2500 : runBlankSteps 2500 start0 = start2500 := by
  rw [show 2500 = 2000 + 500 from rfl, steps_add, through2000, from2000]
def start3000 : Config := ⟨124, -54, 174846, 17771392113573786⟩
theorem from2500 : runBlankSteps 500 start2500 = start3000 := by decide
theorem through3000 : runBlankSteps 3000 start0 = start3000 := by
  rw [show 3000 = 2500 + 500 from rfl, steps_add, through2500, from2500]
def start3500 : Config := ⟨117, -68, 170, 291166488397384308733⟩
theorem from3000 : runBlankSteps 500 start3000 = start3500 := by decide
theorem through3500 : runBlankSteps 3500 start0 = start3500 := by
  rw [show 3500 = 3000 + 500 from rfl, steps_add, through3000, from3000]
def start4000 : Config := ⟨49, -30, 188428108955647, 1059257513⟩
theorem from3500 : runBlankSteps 500 start3500 = start4000 := by decide
theorem through4000 : runBlankSteps 4000 start0 = start4000 := by
  rw [show 4000 = 3500 + 500 from rfl, steps_add, through3500, from3500]
def start4500 : Config := ⟨179, -30, 3023101650534399, 1059257513⟩
theorem from4000 : runBlankSteps 500 start4000 = start4500 := by decide
theorem through4500 : runBlankSteps 4500 start0 = start4500 := by
  rw [show 4500 = 4000 + 500 from rfl, steps_add, through4000, from4000]
def start5000 : Config := ⟨95, -82, 2, 4770471745339797943285243⟩
theorem from4500 : runBlankSteps 500 start4500 = start5000 := by decide
theorem through5000 : runBlankSteps 5000 start0 = start5000 := by
  rw [show 5000 = 4500 + 500 from rfl, steps_add, through4500, from4500]
def start5500 : Config := ⟨56, -44, 11818386063359, 17354875101183⟩
theorem from5000 : runBlankSteps 500 start5000 = start5500 := by decide
theorem through5500 : runBlankSteps 5500 start0 = start5500 := by
  rw [show 5500 = 5000 + 500 from rfl, steps_add, through5000, from5000]
def start6000 : Config := ⟨49, -62, 180344167, 4549476380672262143⟩
theorem from5500 : runBlankSteps 500 start5500 = start6000 := by decide
theorem through6000 : runBlankSteps 6000 start0 = start6000 := by
  rw [show 6000 = 5500 + 500 from rfl, steps_add, through5500, from5500]
def start6500 : Config := ⟨70, -68, 11271851, 291166488019427393532⟩
theorem from6000 : runBlankSteps 500 start6000 = start6500 := by decide
theorem through6500 : runBlankSteps 6500 start0 = start6500 := by
  rw [show 6500 = 6000 + 500 from rfl, steps_add, through6000, from6000]
def start7000 : Config := ⟨70, -56, 46165315583, 71085568359923711⟩
theorem from6500 : runBlankSteps 500 start6500 = start7000 := by decide
theorem through7000 : runBlankSteps 7000 start0 = start7000 := by
  rw [show 7000 = 6500 + 500 from rfl, steps_add, through6500, from6500]
def start7500 : Config := ⟨51, -52, 738555723775, 4442848022102015⟩
theorem from7000 : runBlankSteps 500 start7000 = start7500 := by decide
theorem through7500 : runBlankSteps 7500 start0 = start7500 := by
  rw [show 7500 = 7000 + 500 from rfl, steps_add, through7000, from7000]
def start8000 : Config := ⟨163, -24, 198110673595749366341, 16550898⟩
theorem from7500 : runBlankSteps 500 start7500 = start8000 := by decide
theorem through8000 : runBlankSteps 8000 start0 = start8000 := by
  rw [show 8000 = 7500 + 500 from rfl, steps_add, through7500, from7500]
def start8500 : Config := ⟨128, -72, 703148, 4658663808035960389631⟩
theorem from8000 : runBlankSteps 500 start8000 = start8500 := by decide
theorem through8500 : runBlankSteps 8500 start0 = start8500 := by
  rw [show 8500 = 8000 + 500 from rfl, steps_add, through8000, from8000]
def start9000 : Config := ⟨51, -72, 701785, 4658663807623643529215⟩
theorem from8500 : runBlankSteps 500 start8500 = start9000 := by decide
theorem through9000 : runBlankSteps 9000 start0 = start9000 := by
  rw [show 9000 = 8500 + 500 from rfl, steps_add, through8500, from8500]
def start9500 : Config := ⟨173, -28, 12297993576209448900, 264814378⟩
theorem from9000 : runBlankSteps 500 start9000 = start9500 := by decide
theorem through9500 : runBlankSteps 9500 start0 = start9500 := by
  rw [show 9500 = 9000 + 500 from rfl, steps_add, through9000, from9000]
def start10000 : Config := ⟨116, -62, 3042263039, 4549476655550169087⟩
theorem from9500 : runBlankSteps 500 start9500 = start10000 := by decide
theorem through10000 : runBlankSteps 10000 start0 = start10000 := by
  rw [show 10000 = 9500 + 500 from rfl, steps_add, through9500, from9500]
def start10500 : Config := ⟨124, -86, 2906, 76327552104777221398330986⟩
theorem from10000 : runBlankSteps 500 start10000 = start10500 := by decide
theorem through10500 : runBlankSteps 10500 start0 = start10500 := by
  rw [show 10500 = 10000 + 500 from rfl, steps_add, through10000, from10000]
def start11000 : Config := ⟨136, -24, 53520705914076936536049, 16550899⟩
theorem from10500 : runBlankSteps 500 start10500 = start11000 := by decide
theorem through11000 : runBlankSteps 11000 start0 = start11000 := by
  rw [show 11000 = 10500 + 500 from rfl, steps_add, through10500, from10500]
def start11500 : Config := ⟨133, -100, 2, 1250550601878753788216148088149⟩
theorem from11000 : runBlankSteps 500 start11000 = start11500 := by decide
theorem through11500 : runBlankSteps 11500 start0 = start11500 := by
  rw [show 11500 = 11000 + 500 from rfl, steps_add, through11000, from11000]
def start12000 : Config := ⟨116, -40, 3074524782331428863, 1084679742719⟩
theorem from11500 : runBlankSteps 500 start11500 = start12000 := by decide
theorem through12000 : runBlankSteps 12000 start0 = start12000 := by
  rw [show 12000 = 11500 + 500 from rfl, steps_add, through11500, from11500]
def start12500 : Config := ⟨142, -16, 207131553227912840304641743, 64651⟩
theorem from12000 : runBlankSteps 500 start12000 = start12500 := by decide
theorem through12500 : runBlankSteps 12500 start0 = start12500 := by
  rw [show 12500 = 12000 + 500 from rfl, steps_add, through12000, from12000]
def start13000 : Config := ⟨51, -62, 2943516409855, 4549476509521281023⟩
theorem from12500 : runBlankSteps 500 start12500 = start13000 := by decide
theorem through13000 : runBlankSteps 13000 start0 = start13000 := by
  rw [show 13000 = 12500 + 500 from rfl, steps_add, through12500, from12500]
def start13500 : Config := ⟨128, -74, 5726654463, 18634655782999167074303⟩
theorem from13000 : runBlankSteps 500 start13000 = start13500 := by decide
theorem through13500 : runBlankSteps 13500 start0 = start13500 := by
  rw [show 13500 = 13000 + 500 from rfl, steps_add, through13000, from13000]
def start14000 : Config := ⟨70, -64, 5864094171135, 18197905007292973055⟩
theorem from13500 : runBlankSteps 500 start13500 = start14000 := by decide
theorem through14000 : runBlankSteps 14000 start0 = start14000 := by
  rw [show 14000 = 13500 + 500 from rfl, steps_add, through13500, from13500]
def start14500 : Config := ⟨116, -64, 23479218864127, 18197911398204309503⟩
theorem from14000 : runBlankSteps 500 start14000 = start14500 := by decide
theorem through14500 : runBlankSteps 14500 start0 = start14500 := by
  rw [show 14500 = 14000 + 500 from rfl, steps_add, through14000, from14000]
def start15000 : Config := ⟨70, -72, 91626471423, 4658665142018442788863⟩
theorem from14500 : runBlankSteps 500 start14500 = start15000 := by decide
theorem through15000 : runBlankSteps 15000 start0 = start15000 := by
  rw [show 15000 = 14500 + 500 from rfl, steps_add, through14500, from14500]
def start15500 : Config := ⟨128, -42, 98383174553489637375, 4338719588351⟩
theorem from15000 : runBlankSteps 500 start15000 = start15500 := by decide
theorem through15500 : runBlankSteps 15500 start0 = start15500 := by
  rw [show 15500 = 15000 + 500 from rfl, steps_add, through15000, from15000]
def start15940 : Config := ⟨156, -22, 103162235640599950001176575, 4137724⟩
theorem from15500 : runBlankSteps 440 start15500 = start15940 := by decide
theorem through15940 : runBlankSteps 15940 start0 = start15940 := by
  rw [show 15940 = 15500 + 440 from rfl, steps_add, through15500, from15500]
end Replay191


