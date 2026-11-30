-- Prove2me | Definitions.hex_20.hex_b9.Def_IntegerLattice_BoundedSearchSections
-- name    : IntegerLattice_BoundedSearchSections
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-11-27T20:23:12.469198+00:00
-- url     : https://prove2.me/theorems/20b906b8-4d49-47ad-82fc-36051c6b9292
-- title:
--   Bounded affine lattice sections, child tasks, and the search potential
-- statement:
--   Data of an integral affine frame, a rational ellipsoid or an integer interval on a section, and an encoded finite list of children. A valid section contains all feasible lattice points in its search region. A certified transition chooses an integer query and replaces a strictly separated task by valid sections with equivalent feasibility and smaller total natural-number potential.
-- source:
--   T. Koana and S. Kumabe, High-Multiplicity Bin Packing is FPT, Lemma 5. Data for a constructive proof in the separation-oracle model. https://arxiv.org/abs/2609.16923

import Mathlib
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation

/-! A bounded integer section of a rational separation problem. A transition returns a lattice query point. A strict separating row certifies replacement by finitely many valid children, preservation of integer feasibility, and strict decrease of the total search potential. -/

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

noncomputable section
namespace PackingPolarBits
abbrev W := List Bool
end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits

def firstRat (w : W) := (readRational w).1
def rawLess (x : SignedWords×SignedWords) := rationalSign (canonicalSub x)
end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits
noncomputable section
namespace PackingFlatMachine

def wzero : SignedWords := codeWords (rationalCode 0)
def word (x : ℚ) : SignedWords := codeWords (rationalCode x)
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine
noncomputable section
namespace PackingNativeMetric
def normalize (a : SignedWords) :=firstRat (rationalBits a)
def mulQ (a : SignedWords×SignedWords) :=normalize (canonicalMul a)
def subQ (a : SignedWords×SignedWords) :=normalize (canonicalSub a)
def divQ (a : SignedWords×SignedWords) :=normalize (canonicalDiv a)
end PackingNativeMetric
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric
noncomputable section
namespace PackingNativeMatrices
abbrev rectangle {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) : SignedMatrix := List.ofFn fun i=>List.ofFn fun j=>word (A i j)
abbrev vec {k : ℕ} (v : Fin k→ℚ) : SignedVector := List.ofFn fun j=>word (v j)
def normalized (M : SignedMatrix) :=M.map (List.map normalize)
def column (s : ℕ×SignedMatrix) :=s.2.map fun row=>(row.drop s.1).headD wzero
def transpose (s : ℕ×SignedMatrix) :=(List.range s.1).map fun j=>column (j,s.2)
def dot (s : SignedVector×SignedVector) :=normalize (signedDot s)
def cross (s : SignedMatrix×SignedMatrix) :=s.1.map fun r=>s.2.map fun c=>dot (r,c)
def mul (s : ℕ×(SignedMatrix×SignedMatrix)) :=cross (s.2.1,transpose (s.1,s.2.2))
def naturalWord (w : List Bool) :=normalize (unsignedIntegerWord w)
def scale (s : SignedMatrix×SignedWords) :=s.1.map fun r=>r.map fun w=>PackingNativeMetric.mulQ (w,s.2)
end PackingNativeMatrices
end
end

section
noncomputable section
open EdgeSublinearMWIS.Main.GLS.RationalRounding
namespace PackingRationalMetric
def Fits (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^s ∧ q.den ≤ 2^s
end PackingRationalMetric
end
end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices
noncomputable section
namespace PackingBranchTape
def floorCode (w : SignedWords) :=normalize (signedFloorWords w)
def add (s : SignedWords×SignedWords) :=normalize (canonicalAdd s)
def dyadic (k : ℕ) :=normalize (dyadicUnitWord k)
def natural (k : ℕ) :=normalize (naturalSignedWord k)
def power (k : ℕ) :=naturalWord (powerTwoWord k)
def matVec (s : SignedMatrix×SignedVector) :=s.1.map fun r=>dot (r,s.2)
def square (x : SignedWords) :=PackingNativeMetric.mulQ (x,x)
def epsilon (n : ℕ) :=dyadic (2*n+4)
end PackingBranchTape
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric
noncomputable section
namespace PackingNativeInverse
abbrev MatQ (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Height {m n : ℕ} (s : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) := ∀ i j,Fits s (A i j)
end PackingNativeInverse
end
end

section
open Finset Matrix HMBinPacking
noncomputable section
namespace PackingAffineSlice
def evaluate {n k : ℕ} {R : Type} [CommRing R] (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (z : Fin k→R) :
    Fin n→R :=fun i=>(v i:R)+∑ j,(U i j:R)*z j
def preimage {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (Q : Set (Fin n→ℝ)) :=
  {z : Fin k→ℝ | evaluate U v z∈Q}
end PackingAffineSlice
end
end

section
open Matrix Finset
noncomputable section
namespace PackingAffineSlice
/-- An affine integral coordinate system. The inverse rows recover the local coordinates of each lifted lattice point. -/
structure Frame (N k : ℕ) where
  columns : Matrix (Fin N) (Fin k) ℤ
  inverseRows : Matrix (Fin k) (Fin N) ℤ
  origin : Fin N→ℤ
  leftInverse : inverseRows*columns=1
  atOrigin : inverseRows *ᵥ origin=0
def identity (N : ℕ) : Frame N N :=⟨1,1,0,by simp,by simp⟩
end PackingAffineSlice
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingAffineSlice
noncomputable section
namespace PackingFrameTape
abbrev lift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ :=A.map (Int.cast : ℤ→ℚ)
abbrev liftVec {n : ℕ} (v : Fin n→ℤ) :=fun i=>(v i:ℚ)
abbrev FrameCode:=SignedMatrix×(SignedMatrix×SignedVector)
def code {m n : ℕ} (F : Frame m n) : FrameCode :=(rectangle (lift F.columns),rectangle (lift F.inverseRows),PackingNativeMatrices.vec (liftVec F.origin))
def addVector (s : SignedVector×SignedVector) :=
  (List.range s.1.length).map fun i=>PackingBranchTape.add ((s.1.drop i).headD wzero,(s.2.drop i).headD wzero)
def scaled (s : SignedVector×SignedWords) :=s.1.map fun w=>mulQ (w,s.2)
def omitLast {α : Type} (r : List α) :=r.reverse.tail.reverse
abbrev ChildArgs := FrameCode×((SignedMatrix×SignedMatrix)×SignedWords)
abbrev FramePair := (SignedMatrix×SignedMatrix)×(SignedVector×SignedWords)
def transport (s : ChildArgs) : FramePair :=
  ((PackingNativeMatrices.mul (s.2.1.1.length,s.1.1,s.2.1.1),PackingNativeMatrices.mul (s.1.1.length,s.2.1.2,s.1.2.1)),s.1.2.2,s.2.2)
def finish (s : FramePair) : FrameCode :=(s.1.1.map omitLast,omitLast s.1.2,
  addVector (s.2.1,scaled (column (s.1.2.length.pred,s.1.1),s.2.2)))
def child (s : ChildArgs) :=finish (transport s)
end PackingFrameTape
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices
open EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis
noncomputable section
namespace PackingDecodedLattice
abbrev liftQ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :=(Int.castRingHom ℚ).mapMatrix B
end PackingDecodedLattice
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingAffineSlice
open HMBinPacking EdgeSublinearMWIS.Main.GLS EllipsoidIteration EllipsoidRounding
noncomputable section
namespace PackingLocalCut
abbrev Word:=List Bool
def vectorDen (w : SignedVector) :=wordProduct (w.map fun a=>a.2.2)
def normal (w : SignedVector) :=scaled (w,naturalWord (vectorDen w))
def parse (s : ℕ×Word) :=(readMany s.1 s.2.tail).1
def rowNormal (s : (ℕ×SignedMatrix)×Word) :=
  normal (matVec (transpose (s.1.1,s.1.2),parse (s.1.2.length,s.2)))
def nonzero (v : SignedVector) :=rawLess (wzero,dot (v,v))
end PackingLocalCut
end
end

section
open Matrix Finset EdgeSublinearMWIS.Main.GLS
open RationalRounding EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
open PackingRationalMetric
noncomputable section
namespace PackingStoredShape
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
def radius (B j : ℕ) : ℝ :=2^(B+2*j)
def centerLimit (B j : ℕ) : ℝ :=2^(B+4*j+1)
def height (B j n : ℕ) :=4*B+12*j+8*n+32
def inside {n : ℕ} (A : Mat n) (c : Fin n→ℚ) (x : Fin n→ℝ) :=
  (x-Cast.realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (x-Cast.realVector c)) ≤ 1
/-- Spectral bounds and binary height bounds for a rational ellipsoid after a known number of cuts. -/
structure Stored {n : ℕ} (B j : ℕ) (A : Mat n) (c : Fin n→ℚ) : Prop where
  pd : (realShape A).PosDef
  lo : ∀ x : Fin n→ℝ,((2:ℝ)^(2*j))⁻¹*(x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x)
  hi : ∀ x : Fin n→ℝ,x ⬝ᵥ (realShape A *ᵥ x) ≤ (radius B j)^2*(x ⬝ᵥ x)
  center : ∀ i,|(c i:ℝ)| ≤ centerLimit B j
  shapeBits : ∀ i l,Fits (height B j n) (A i l)
  centerBits : ∀ i,Fits (height B j n) (c i)
end PackingStoredShape
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
noncomputable section
namespace PackingNodeUpdate
abbrev Input :=(ℕ×ℕ)×(SignedMatrix×(SignedVector×SignedVector))
def factor (n : ℕ) :=square (PackingBranchTape.add (word 1,epsilon n))
def prepare (s : Input) : Input :=(s.1,scale (s.2.1,factor s.1.1),s.2.2)
def store (s : SignedMatrix×SignedVector) :=(normalized s.1,s.2.map normalize)
def update (s : Input) :=store (canonicalEllipsoidUpdate (prepare s))
def zeroVector (n : ℕ) :=List.replicate n wzero
abbrev Diagonal:=ℕ×SignedWords
def diagonal (s : Diagonal) :=(List.range s.1).map fun i=>(List.range s.1).map fun j=>if i=j then s.2 else wzero
def rootShape (s : ℕ×ℕ) :=diagonal (s.1,power (2*s.2))
def ball (n B : ℕ) :=((2:ℚ)^(2*B)) • (1 : Matrix (Fin n) (Fin n) ℚ)
end PackingNodeUpdate
end
end

section
open Finset Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingBranchTape PackingNativeMatrices
noncomputable section
namespace PackingLine
def count (lo hi : ℤ) :=(hi+1-lo).toNat
def midpoint (s : SignedWords×SignedWords) :=floorCode (divQ (PackingBranchTape.add s,word 2))
def yesPoint (s : SignedWords×SignedWords) :=[midpoint s]
def closed (s : SignedWords×SignedWords) :=rawLess (s.2,s.1)
def split (s : Bool×(SignedWords×SignedWords)) :=
  if s.1 then (s.2.1,subQ (midpoint s.2,word 1)) else (PackingBranchTape.add (midpoint s.2,word 1),s.2.2)

end PackingLine
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape
noncomputable section
namespace PackingJobs
abbrev W:=List Bool
abbrev Parameters:=ℕ×(ℕ×(ℕ×ℕ))
abbrev Ell:=SignedMatrix×SignedVector
abbrev Interval:=SignedWords×SignedWords
abbrev Node:=Parameters×(FrameCode×(Ell×Interval))
def make (k b j H : ℕ) (F : FrameCode) (e : Ell) (iv : Interval) : Node :=((k,b,j,H),F,e,iv)
def blank (n : ℕ) :=PackingNodeUpdate.zeroVector n
def neg (w : SignedWords) :=subQ (word 0,w)
def initialInterval (b : ℕ) : Interval :=let x:=power (4*b);(neg x,x)
abbrev Start:= (ℕ×(ℕ×ℕ))×FrameCode
def start (s : Start) : Node :=
  make s.1.1 s.1.2.1 0 s.1.2.2 s.2 (PackingNodeUpdate.rootShape (s.1.1,4*s.1.2.1),blank s.1.1) (initialInterval s.1.2.1)
abbrev Slice:=Node×((SignedMatrix×SignedMatrix)×SignedWords)
def degree (H : ℕ) :=2*H+1
def nextBound (H b : ℕ) :=H^40*(b+1)
def childAt (v : ℕ×Slice) :=
  let x:=v.2.1
  let offset:=PackingBranchTape.add (subQ (v.2.2.2,natural x.1.2.2.2),natural v.1)
  let f:=PackingFrameTape.child (x.2.1,v.2.2.1,offset)
  start ((x.1.1.pred,nextBound x.1.2.2.2 x.1.2.1,x.1.2.2.2),f)
def generated (s : Slice) :=(List.range (degree s.1.1.2.2.2)).map (fun i=>childAt (i,s))
end PackingJobs
end
end

section
open Finset Matrix
noncomputable section
namespace PackingLatticeVolume
def limit (n B : ℕ) :=8*(n+1)*(n*B+1)
end PackingLatticeVolume
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric
open PackingNativeInverse PackingDecodedLattice PackingBranchTape
open EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
open scoped Classical
namespace PackingNodeChoice
abbrev Reply:=Bool×(SignedVector×SignedWords)
abbrev ZMat (n : ℕ) :=Matrix (Fin n) (Fin n) ℤ
abbrev coordinate {n : ℕ} (V : ZMat n) (c : Fin n→ℚ) :=liftQ V *ᵥ c
def candidate {n : ℕ} (U V : ZMat n) (c : Fin n→ℚ) :=U *ᵥ (fun i=> round ((coordinate V c) i))
def width (n : ℕ) :=n*2^(3*n+4)
end PackingNodeChoice
end
end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric
open PackingNativeInverse PackingDecodedLattice PackingNodeChoice
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
open scoped Classical
namespace PackingPhysicalBranch
def levelBudget (n s : ℕ) :=2^(20*(n+2))*(s+1)
abbrev Output:=Reply×(SignedMatrix×SignedMatrix)
end PackingPhysicalBranch
end
end

section
open Matrix Finset PackingRationalMetric PackingNativeInverse PackingFrameTape PackingAffineSlice
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding PackingStoredShape PackingNodeUpdate
noncomputable section
namespace PackingLayerSize
abbrev FrameBits {n k : ℕ} (b : ℕ) (F : Frame n k) :=
  Height b (lift F.columns) ∧ Height b (lift F.inverseRows) ∧ ∀ i,Fits b (F.origin i:ℚ)
end PackingLayerSize
end
end

section
open Matrix Finset EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidIteration
open PackingStoredShape PackingNodeUpdate PackingRationalMetric PackingAffineSlice PackingLayerSize
noncomputable section
namespace PackingInitialBall
def rate (n : ℕ) := -1/(8*((n:ℝ)+1))
def remaining (n B j : ℕ) :=Real.exp ((j:ℝ)*rate n)*2^(n*B)
end PackingInitialBall
end
end

section
open PackingFlatMachine
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs
open PackingLayerSize PackingStoredShape PackingNativeInverse PackingNativeMetric PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingSearch
/-- An affine lattice section of the original instance. In dimension one the two integer endpoints record the search interval. -/
structure Task (N : ℕ) where
  k : ℕ
  b : ℕ
  j : ℕ
  F : Frame N k
  A : MatQ k
  c : Fin k→ℚ
  lo : ℤ
  hi : ℤ
def encoded {N : ℕ} (t : Task N) : Node :=
  make t.k t.b t.j (PackingNodeChoice.width N) (code t.F) (rectangle t.A,PackingNativeMatrices.vec t.c) (word t.lo,word t.hi)
def initial {N k : ℕ} (b : ℕ) (F : Frame N k) : Task N :=
  ⟨k,b,0,F,PackingNodeUpdate.ball k (4*b),0,-(2:ℤ)^(4*b),(2:ℤ)^(4*b)⟩
def possible {N : ℕ} (Q : Set (Fin N→ℝ)) (t : Task N) := ∃ z : Fin t.k→ℤ,zCast z∈preimage t.F.columns t.F.origin Q
def grow (N b : ℕ) :=nextBound (PackingNodeChoice.width N) b
def allowance (N b0 d : ℕ) :=(grow N)^[d] b0
/-- The dimension and depth budgets, bounds on the affine frame, and geometric containment invariant for a search task. -/
def Valid {N : ℕ} (b0 : ℕ) (Q : Set (Fin N→ℝ)) (t : Task N) : Prop :=
  1≤t.k ∧ t.k≤N ∧ N≤t.b ∧ b0≤t.b ∧ t.b=allowance N b0 (N-t.k) ∧ FrameBits t.b t.F ∧
  (if t.k=1 then
    t.A=PackingNodeUpdate.ball t.k (4*t.b) ∧ t.c=0 ∧ t.j≤4*t.b+2 ∧
    PackingLine.count t.lo t.hi<2^(4*t.b+2-t.j) ∧
    (∀ z : Fin t.k→ℤ,zCast z∈preimage t.F.columns t.F.origin Q → ∀ i,t.lo≤z i ∧ z i≤t.hi) ∧
    |t.lo| ≤ (2:ℤ)^(4*t.b)+t.j ∧ |t.hi| ≤ (2:ℤ)^(4*t.b)+t.j
   else Stored (4*t.b) t.j t.A t.c ∧ t.j≤PackingLatticeVolume.limit t.k (4*t.b) ∧
     Real.sqrt (realShape t.A).det ≤ PackingInitialBall.remaining t.k (4*t.b) t.j ∧
     (∀ z : Fin t.k→ℤ,zCast z∈preimage t.F.columns t.F.origin Q → inside t.A t.c (zCast z)) ∧
     t.lo= -(2:ℤ)^(4*t.b) ∧ t.hi=(2:ℤ)^(4*t.b))
end PackingSearch
end
end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingJobs
noncomputable section
namespace PackingActions
abbrev Result:=PackingPhysicalBranch.Output
abbrev Context:=Node×Result
abbrev Reaction:=Context×PackingJobs.W
def line (s : Node) :=decide (s.1.1=1)
def localPoint (s : Context) :=if line s.1 then PackingLine.yesPoint s.1.2.2.2 else s.2.1.2.1
def intervalFlag (s : SignedVector) :=rawLess (wzero,s.headD wzero)
def pulled (s : Reaction) :=PackingLocalCut.rowNormal ((s.1.1.1.1,s.1.1.2.1.1),s.2)
def advance (s : Node×(Ell×Interval)) :=
  make s.1.1.1 s.1.1.2.1 (s.1.1.2.2.1+1) s.1.1.2.2.2 s.1.2.1 s.2.1 s.2.2
abbrev UpdateInput:=Node×(SignedVector×SignedVector)
def cutting (s : UpdateInput) :=PackingNodeUpdate.update ((s.1.1.1,s.1.1.2.2.1),(s.1.2.2.1.1,s.2.2,s.2.1))
def cutNode (s : Reaction) :=advance (s.1.1,cutting (s.1.1,localPoint s.1,pulled s),s.1.1.2.2.2)
def lineNode (s : Reaction) :=advance (s.1.1,s.1.1.2.2.1,PackingLine.split (intervalFlag (pulled s),s.1.1.2.2.2))
def slices (s : Context) :=generated (s.1,s.2.2,s.2.1.2.2)
/-- The explicit children formed from the current node and its strict separating response. -/
def replace (s : Reaction) : List Node :=
  if line s.1.1 then
    if PackingLine.closed s.1.1.2.2.2 then [] else if PackingLocalCut.nonzero (pulled s) then [lineNode s] else []
  else if s.1.2.1.1 then slices s.1 else if PackingLocalCut.nonzero (pulled s) then [cutNode s] else []
end PackingActions
end
end

section
open PackingJobs PackingSearch PackingLayerSize
noncomputable section
namespace PackingClock
def maxB (N b0 : ℕ) := (2*(PackingNodeChoice.width N)^40)^N*(b0+1)
def fuel (N b0 : ℕ) :=PackingLatticeVolume.limit N (4*maxB N b0)+4*maxB N b0+4
def Wt (G H k j : ℕ) :=G*(degree H+1)^k-j
end PackingClock
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingLayerSize PackingStoredShape PackingFlatMachine PackingNativeInverse PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingExecution
/-- The natural-number potential assigned to one live search task. -/
def weight {N : ℕ} (b0 : ℕ) (t : Task N) :=PackingClock.Wt (PackingClock.fuel N b0) (PackingNodeChoice.width N) t.k t.j
def total {N : ℕ} (b0 : ℕ) (ts : List (Task N)) :=(ts.map (weight b0)).sum
/-- A list of encoded children preserving integer feasibility, each valid, with total potential strictly smaller than the parent potential. -/
structure Reduction {N : ℕ} (b0 : ℕ) (Q : Set (Fin N→ℝ)) (t : Task N) (nodes : List Node) : Prop where
  witness : ∃ ts : List (Task N),nodes=ts.map encoded ∧ (∀ v∈ts,Valid b0 Q v) ∧
    (possible Q t ↔ ∃ v∈ts,possible Q v) ∧ total b0 ts < weight b0 t
def global {N : ℕ} (t : Task N) (z : Fin t.k→ℤ) :=PackingAffineSlice.evaluate t.F.columns t.F.origin z
end PackingExecution
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingStoredShape PackingNativeMatrices PackingActions PackingExecution PackingNodeChoice PackingFlatMachine
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
namespace PackingDecision
def response {k : ℕ} (flag : Bool) (U V : ZMat (k+1)) (c : Fin (k+1)→ℚ) : PackingActions.Result :=
  ((flag,PackingNativeMatrices.vec (liftVec (candidate U V c)),word (⌊coordinate V c (Fin.last k)⌋:ℤ)),rectangle (lift U),rectangle (lift V))
abbrev Algorithm:=Ell→PackingActions.Result
/-- Contract for the lattice branch program on a positive definite rational ellipsoid. It returns a unimodular change of basis and either a bounded range of slices or a nearby integer query. -/
def Spec (F : Algorithm) (time : Ell→ℕ) (P : Polynomial ℕ) :=
  ∀ (k s : ℕ) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ),(realShape A).PosDef → Height s A → (∀i,Fits s (c i)) →
    ∃ (U V : ZMat (k+1)) (flag : Bool), U*V=1 ∧ V*U=1 ∧
      Height (PackingPhysicalBranch.levelBudget (k+1) s) (lift U) ∧ Height (PackingPhysicalBranch.levelBudget (k+1) s) (lift V) ∧
      F (rectangle A,PackingNativeMatrices.vec c)=response flag U V c ∧
      time (rectangle A,PackingNativeMatrices.vec c) ≤ P.eval (PackingPhysicalBranch.levelBudget (k+1) s) ∧
      (if flag then ∀ z : Fin (k+1)→ℤ,inside A c (zCast (U *ᵥ z)) →
         z (Fin.last k)∈Icc (⌊coordinate V c (Fin.last k)⌋-(width (k+1):ℤ)) (⌊coordinate V c (Fin.last k)⌋+(width (k+1):ℤ))
       else let p:=zCast (candidate U V c)
            (Cast.realVector c-p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-p)) ≤ (stepAccuracy (k+1):ℝ)^2 ∧ 1≤Real.sqrt (realShape A).det)
end PackingDecision
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingJobs
open HMBinPacking
noncomputable section
namespace PackingInput
abbrev W:=List Bool
abbrev en:=ExponomialAssortment.FPTAS.encodeNat
abbrev er:=ExponomialAssortment.FPTAS.encodeRat
def input (n : ℕ) (T : ℚ) (σ : ℕ) :=en n++er T++en σ
def rootBudget (n : ℕ) (w : W) :=n+w.length+3
end PackingInput
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingNativeMetric PackingStoredShape PackingNativeMatrices PackingFlatMachine PackingExecution
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingComplexity
/-- A bounded instance with its original-coordinate separation oracle and answer-length exponent. -/
structure World (e : ℕ) where
  n : ℕ
  T : ℚ
  σ : ℕ
  nn : 1≤n
  large : n+HMBinPacking.enc T ≤ σ
  Q : Set (Fin n→ℝ)
  box : ∀x∈Q,∀i,|x i| ≤ (T:ℝ)
  O : List Bool→List Bool
  oracle : ∀ y : Fin n→ℚ,IsSepAnswer Q y (O (encVec y)) ∧ (O (encVec y)).length≤(σ+(encVec y).length)^e
variable {e : ℕ}
def startWord (I : World e) :=PackingInput.input I.n I.T I.σ
def b0 (I : World e) :=PackingInput.rootBudget I.n (startWord I)
def root (I : World e) :=PackingSearch.initial (b0 I) (PackingAffineSlice.identity I.n)
end PackingComplexity
end
end

section
open HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingSearch PackingDecision PackingActions PackingExecution PackingComplexity
noncomputable section
namespace IntegerSectionSearch
/-- Correctness of one query point and of the children generated by every valid strict separating answer. -/
def Step {N : ℕ} (b : ℕ) (Q : Set (Fin N→ℝ)) (t : Task N) (r : PackingActions.Result) :=
  ∃ z : Fin t.k→ℤ,localPoint (encoded t,r)=PackingNativeMatrices.vec (liftVec z) ∧
    ∀ (u : Fin N→ℚ) (α : ℚ), (∀x∈Q,∑ i,(u i:ℝ)*x i≤(α:ℝ)) →
      (α:ℝ)<∑ i,(u i:ℝ)*((liftVec (global t z) i:ℚ):ℝ) →
      Reduction b Q t (replace ((encoded t,r),false::(encVec u++ExponomialAssortment.FPTAS.encodeRat α)))
/-- The initial section is valid and every valid section admits the certified transition. -/
def Invariants : Prop :=
  (∀ (e : ℕ) (I : World e),Valid (b0 I) I.Q (root I)) ∧
  (∀ (alg : Algorithm) (time : PackingJobs.Ell→ℕ) (P : Polynomial ℕ),Spec alg time P →
    ∀ (N b : ℕ) (Q : Set (Fin N→ℝ)), (∀x∈Q,∀i,|x i|≤(2:ℝ)^b) →
    ∀ t : Task N,Valid b Q t → Step b Q t (alg (encoded t).2.2.1))

open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingStoredShape PackingNativeMatrices PackingActions PackingExecution PackingNodeChoice PackingFlatMachine
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
end IntegerSectionSearch
end
end


