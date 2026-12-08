-- Prove2me | Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace
-- name    : Section5Verified_HermitePortableTrace
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-08T12:54:11.846485+00:00
-- url     : https://prove2.me/theorems/253ddcf4-6752-5f9a-9ede-8c71ef18fd5d
-- title:
--   Straight-line fixed-point Hermite threshold compiler
-- statement:
--   Emit the integer instructions for tag lookup, clipped sample coordinates, the window, the low-degree Hermite and oscillatory branches, and the final coin comparison. The compiler allocates fresh registers sequentially. The arithmetic domain and input-magnitude functions specify the local checks for each instruction.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile

open QAlgorithms Section5Verified.HermiteArithmetic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace HermiteArithmeticTrace

structure Build (m : ℕ) where
  next : ℕ
  code : List Instruction

abbrev Emitter (m : ℕ) := StateM (Build m)

def emit {m : ℕ} (op : Operation) : Emitter m ℕ :=
  fun s => (s.next, ⟨s.next+1,s.code ++ [⟨op,s.next⟩]⟩)

def constant {m : ℕ} (a : ℤ) : Emitter m ℕ := emit (.constant a)
def neg {m : ℕ} (a : ℕ) : Emitter m ℕ := emit (.neg a)
def add {m : ℕ} (a b : ℕ) : Emitter m ℕ := emit (.add a b)

def sub {m : ℕ} (x y : ℕ) : Emitter m ℕ := do add x (← neg y)

def prod {m : ℕ} (x y : ℕ) : Emitter m ℕ := emit (.mul x y)

def div {m : ℕ} (x y : ℕ) : Emitter m ℕ := emit (.div x y)

def root {r : ℕ} (hr : 3 ≤ r) (x : ℕ) : Emitter (r*2) ℕ :=
  emit (.sqrt x)

def chooseBySign {m : ℕ} (test yes no : ℕ) : Emitter m ℕ :=
  emit (.select test yes no)

def min {m : ℕ} (a b : ℕ) : Emitter m ℕ := do
  chooseBySign (← sub a b) a b

def max {m : ℕ} (a b : ℕ) : Emitter m ℕ := do
  chooseBySign (← sub a b) b a

def clip {m : ℕ} (a b x : ℕ) : Emitter m ℕ := do max a (← min b x)

def product {m : ℕ} (scale a b : ℕ) : Emitter m ℕ := do div (← prod a b) scale

def quotient {m : ℕ} (scale a b : ℕ) : Emitter m ℕ := do div (← prod a scale) b

def multiplyConst {m : ℕ} (a : ℕ) (b : ℤ) : Emitter m ℕ := do prod (← constant b) a

def hornerFromWires {m : ℕ} (scale t : ℕ) (cs : List ℕ) : Emitter m ℕ :=
  match cs with
  | [] => constant 0
  | c::cs => do add c (← product scale t (← hornerFromWires scale t cs))

def hornerConstants {m : ℕ} (scale t : ℕ) (cs : List ℤ) : Emitter m ℕ := do
  hornerFromWires scale t (← cs.mapM constant)

structure Inputs where
  offset : ℕ
  twiceLambda : ℕ
  packetScale : ℕ
  isLow : ℕ
  isOdd : ℕ
  isNegative : ℕ
  lowCoefficients : List ℕ

def profileCoordinates {r : ℕ} (hr : 3 ≤ r) (p : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) : Emitter (r*2) (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let scale ← constant (HermiteIntegerEvaluator.scale p)
  let zero ← constant 0
  let two ← constant 2
  let four ← constant 4
  let half ← div scale two
  let lam ← prod i.twiceLambda half
  let tmp1 ← prod lam scale
  let d ← root hr tmp1
  let grid ← constant C.gridStep
  let x ← prod i.offset grid
  let ub ← constant C.boundU
  let tmp2 ← neg ub
  let tmp3 ← prod two d
  let tmp4 ← quotient scale x tmp3
  let u ← clip tmp2 ub tmp4
  let u₂ ← product scale u u
  pure (scale,zero,two,four,lam,d,u,u₂)

def profileWindow {m : ℕ} (scale zero u₂ : ℕ) : Emitter m ℕ := do
  let tmp5 ← multiplyConst u₂ 100
  let tmp6 ← multiplyConst scale 64
  let tmp7 ← sub tmp5 tmp6
  let tmp8 ← constant 17
  let arg ← div tmp7 tmp8
  let v ← clip zero scale arg
  let v₂ ← product scale v v
  let v₃ ← product scale v v₂
  let tmp9 ← multiplyConst scale 10
  let tmp10 ← multiplyConst v 15
  let tmp11 ← sub tmp9 tmp10
  let tmp12 ← multiplyConst v₂ 6
  let tmp13 ← add tmp11 tmp12
  let ramp ← product scale v₃ tmp13
  let window ← sub scale ramp
  pure window

def profileLow {m : ℕ} (scale zero lam u u₂ : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) : Emitter m ℕ := do
  let lowLam ← chooseBySign i.isLow lam zero
  let tmp14 ← product scale lowLam u₂
  let tmp15 ← neg tmp14
  let tmp16 ← constant C.lowExpScale
  let lowExponent ← div tmp15 tmp16
  let lowExp ← hornerConstants scale lowExponent C.expCoefficients
  let tmp17 ← hornerFromWires scale u i.lowCoefficients
  let low ← product scale tmp17 lowExp
  pure low

def profilePhase {r : ℕ} (hr : 3 ≤ r) (scale two u u₂ lam : ℕ) (C : HermiteIntegerEvaluator.Constants) : Emitter (r*2) (ℕ × ℕ) := do
  let tmp18 ← sub scale u₂
  let tmp19 ← prod tmp18 scale
  let g ← root hr tmp19
  let tmp20 ← add scale g
  let t ← quotient scale u tmp20
  let t₂ ← product scale t t
  let tmp21 ← hornerConstants scale t₂ C.arctanCoefficients
  let arctan ← product scale t tmp21
  let tmp22 ← product scale u g
  let tmp23 ← prod two arctan
  let tmp24 ← add tmp22 tmp23
  let θ ← product scale lam tmp24
  pure (g,θ)

def profileHigh {r : ℕ} (hr : 3 ≤ r) (scale two four θ d g : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) : Emitter (r*2) ℕ := do
  let period ← constant C.period
  let tmp25 ← prod two θ
  let tmp26 ← add tmp25 period
  let tmp27 ← prod two period
  let wraps ← div tmp26 tmp27
  let tmp28 ← prod period wraps
  let reduced ← sub θ tmp28
  let tTrig ← div reduced four
  let tTrig₂ ← product scale tTrig tTrig
  let cos ← hornerConstants scale tTrig₂ C.cosCoefficients
  let tmp29 ← hornerConstants scale tTrig₂ C.sinCoefficients
  let sin ← product scale tTrig tmp29
  let trig ← chooseBySign i.isOdd sin cos
  let tmp30 ← neg trig
  let signed ← chooseBySign i.isNegative tmp30 trig
  let tmp31 ← product scale d g
  let tmp32 ← prod tmp31 scale
  let denom ← root hr tmp32
  let high ← quotient scale signed denom
  pure high

def profileThreshold {m : ℕ} (scale zero two low high window : ℕ) (i : Inputs) : Emitter m ℕ := do
  let body ← chooseBySign i.isLow low high
  let tmp33 ← product scale window body
  let value ← product scale i.packetScale tmp33
  let tmp34 ← constant 1
  let top ← sub scale tmp34
  let tmp35 ← add scale value
  let tmp36 ← div tmp35 two
  clip zero top tmp36

def compileProfile {r : ℕ} (hr : 3 ≤ r) (p : ℕ)
    (C : HermiteIntegerEvaluator.Constants) (i : Inputs) : Emitter (r*2) ℕ := do
  let data ← profileCoordinates hr p C i
  let (scale, zero, two, four, lam, d, u, u₂) := data
  let window ← profileWindow scale zero u₂
  let low ← profileLow scale zero lam u u₂ C i
  let phase ← profilePhase hr scale two u u₂ lam C
  let (g, θ) := phase
  let high ← profileHigh hr scale two four θ d g C i
  profileThreshold scale zero two low high window i

def widthThreshold (q w : ℕ) : ℤ := (2^(2*(w-2)-q):ℕ)-1

def selectScale {m : ℕ} (C : HermiteIntegerEvaluator.Constants) (q k current : ℕ)
    (xs : List ℕ) : Emitter m ℕ :=
  match xs with
  | [] => pure current
  | w::ws => do
    let pred ← sub k (← constant (widthThreshold q w))
    let selected ← chooseBySign pred current (← constant (C.packetScale w))
    selectScale C q k selected ws

def selectLowCoefficient {m : ℕ} (C : HermiteIntegerEvaluator.Constants) (k j current : ℕ)
    (xs : List ℕ) : Emitter m ℕ :=
  match xs with
  | [] => pure current
  | d::ds => do
    let pred ← sub k (← constant d)
    let selected ← chooseBySign pred current (← constant ((C.lowCoefficients d).getD j 0))
    selectLowCoefficient C k j selected ds

def compileTag {m : ℕ} (K q k j isOdd isNegative : ℕ)
    (C : HermiteIntegerEvaluator.Constants) : Emitter m Inputs := do
  let zero ← constant 0
  let offset ← sub j (← constant (2^(q-1)))
  let twiceLambda ← add (← multiplyConst k 2) (← constant 1)
  let isLow ← sub k (← constant K)
  let packetScale ← selectScale C q k zero (List.range (q+1))
  let lowCoefficients ← (List.range (K+1)).mapM
    (fun j => selectLowCoefficient C k j zero (List.range K))
  pure ⟨offset,twiceLambda,packetScale,isLow,isOdd,isNegative,lowCoefficients⟩

def compileComparator {r : ℕ} (hr : 3 ≤ r) (K q p : ℕ)
    (C : HermiteIntegerEvaluator.Constants) (deg sample odd neg random : ℕ) : Emitter (r*2) ℕ := do
  let tag ← compileTag K q deg sample odd neg C
  let threshold ← compileProfile hr p C tag
  chooseBySign (← sub random threshold) (← constant 0) (← constant 1)


def trace (r K q p : ℕ) (hr : 3 ≤ r) (C : HermiteIntegerEvaluator.Constants) :
    ℕ × Build (r*2) :=
  compileComparator hr K q p C 0 1 2 3 4 ⟨5,[]⟩

end HermiteArithmeticTrace

namespace Section5Verified.HermiteArithmetic

def Operation.domain (u : ℕ → ℤ) : Operation → Prop
  | .div _ b => 0 < u b
  | .sqrt a => 0 ≤ u a
  | _ => True

def Operation.inputs (u : ℕ → ℤ) : Operation → List ℤ
  | .constant a => [a]
  | .neg a | .sqrt a => [u a]
  | .add a b | .mul a b | .div a b => [u a,u b]
  | .select a b c => [u a,u b,u c]

end Section5Verified.HermiteArithmetic


