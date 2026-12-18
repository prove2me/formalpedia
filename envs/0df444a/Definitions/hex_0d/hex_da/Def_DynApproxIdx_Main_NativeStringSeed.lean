-- Prove2me | Definitions.hex_0d.hex_da.Def_DynApproxIdx_Main_NativeStringSeed
-- name    : DynApproxIdx_Main_NativeStringSeed
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:56:56.419597+00:00
-- url     : https://prove2.me/theorems/0dda9ba9-8a3e-5af8-904b-6f7b72d952e1
-- title:
--   Initialize one-letter strings and clone native handles
-- statement:
--   A fixed command builds the LCE rows for one letter and updates the chosen handle in 36n+8 bounded steps for n shared rounds. It uses the shared unary-power dictionary and mask planes. Two free intervals advance by 10n+3 and 18n words. A second fixed command copies an existing handle or the sentinel in four bounded steps without moving either interval.
-- source:
--   Derived native string infrastructure for Dynamic Approximate Text Indexing.

import Definitions.hex_bc.hex_a1.Def_DynApproxIdx_Main_NativeStringBoot


namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def blast (p : Expr) : ℕ → List Expr → Cmd
  | _,[] => .skip
  | i,e::es => .seq (.store (p+.lit i) e) (blast p (i+1) es)

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open NativeContextRead (base)
open NativeParseInfo (leaf)

def fetch : Cmd := .seq (.set 9 (.load (reg 5+reg 4))) (.set 10 (.load (reg 6+reg 9)))
def rowValues : List Expr := [reg 0,1,0,0,reg 2,reg 0,1,1,0,reg 2+9]
def tipValues (id bit : Expr) : List Expr := [1,1,1,id+1,id+1,1,1,bit,bit]
def cacheValues := tipValues (reg 4) 0 ++ tipValues (reg 9) (reg 10)
def cachePtr := reg 2+32*reg 0+10
def writeRows : Cmd := .seq (blast (reg 1) 0 rowValues) (blast cachePtr 0 cacheValues)
def advance : Cmd := .seq (.set 1 (reg 1+10)) (.seq (.set 2 (reg 2+18))
  (.seq (.set 3 (reg 3-1)) (.seq (.set 4 (reg 9)) (.set 6 (reg 6+reg 7)))))
def body : Cmd := .seq fetch (.seq writeRows advance)
def closeRows := blast (reg 1) 0 [reg 4+1,reg 8,0]
def seed : Cmd := .seq (.whileLt 0 (reg 3) body) closeRows

def pos (C p : ℕ) := base C p+10

structure Args (p D C n id N M stride x : ℕ) (s : NatState) : Prop where
  source : s.mem 0=p
  rows : s.mem 1=D
  comp : s.mem 2=C
  rounds : s.mem 3=n
  token : s.mem 4=id
  powers : s.mem 5=N
  masks : s.mem 6=M
  jump : s.mem 7=stride
  raw : s.mem 8=x

structure Space (R q p D C n N M stride x : ℕ) : Prop where
  low : 128 ≤ p
  floor : p ≤ D
  rows : D+10*n+3 ≤ pos C p
  cache : pos C p+18*n ≤ q
  fit : q ≤ R
  next : q ≤ N
  nextFit : N+stride ≤ R
  masks : q ≤ M
  masksFit : M+n*stride ≤ R
  raw : x<R
  stridePos : 0<stride

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open NativeParseInfo (flag)
open NativeContextRead (base)

/-- The shared dictionary supplies one unary-power edge per level. Its
mask planes are read at the interned id. There is no parse row input. -/
inductive Meta (stride N : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (m : ℕ → ℕ) : ℕ → ParseSymbol → List (Finset ParseSymbol) → Prop where
  | last {M a} (small : name a < stride) (dec : inv (name a)=a) : Meta stride N name inv m M a []
  | step {M a S masks} (small : name a < stride) (dec : inv (name a)=a)
      (dict : m (N+name a)=name (.power a 1))
      (mask : m (M+name (.power a 1))=flag (.half S) (.power a 1))
      (tail : Meta stride N name inv m (M+stride) (.power a 1) masks) :
      Meta stride N name inv m M a (S::masks)

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open NativeLiteralSliceEqual
open Boot (schedule)
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def endAt (D n : ℕ) := D+10*n

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)
open RangeTree.RAM

/-- Two independent bump intervals. The source address p stays fixed, so
the factor 32 in the companion map is paid just once for the whole batch. -/
def Free (p D C L K q : ℕ) (m m' : ℕ → ℕ) :=
  ∀ j, 128 ≤ j → j<q → (j<D ∨ L≤j) → (j<pos C p ∨ K≤j) → m' j=m j

def Spare (p D C L K R H q B b : ℕ) (masks : List (Finset ParseSymbol))
    (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol) (m : ℕ → ℕ) (T : Corpus) :=
  ∀ m', Free p D C L K q m m' → Pool p R H q B b (schedule masks) name inv m' T

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

/-- The caller supplies the slot, directory base and terminal address
in registers 11, 12 and 13 respectively. The tag is followed by [x,0]. -/
def commit := blast (reg 11) 0 [1,reg 13+1,reg 12,reg 13]
def initializeWord := Cmd.seq seed commit

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)
open RangeTree.RAM

structure Dest (d D n : ℕ) (s : NatState) : Prop where
  dest : s.mem 11=d
  rows : s.mem 12=D
  tag : s.mem 13=endAt D n

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open StaticErrataOracleIndex (Corpus wordAt)

def address (h : ℕ) := reg 16+4+4*reg h
def mirror : ℕ → Cmd
  | 0 => .skip
  | n+1 => .seq (mirror n) (.store (address 18+.lit n) (.load (address 17+.lit n)))
def clone := mirror 4

structure Mirror (src d n : ℕ) (s t : NatState) : Prop where
  inp : t.input=s.input
  out : t.output=s.output
  copied : ∀ j < n, t.mem (d+j)=s.mem (src+j)
  same : ∀ j, (j<d ∨ d+n≤j) → t.mem j=s.mem j

end DynApproxIdx.Main.StringDrivers.Seed

namespace DynApproxIdx.Main.StringDrivers.Seed
open RangeTree.RAM
open StaticErrataOracleIndex (Corpus wordAt)
open Boot (schedule)

/-- A native constructor, a handle copy, and capacity for subsequent calls.
The singleton path uses a shared read-only dictionary, not prebuilt parse rows. -/
def InstallSpec : Prop :=
  initializeWord.room ∧ clone.room ∧
  ∀ (R H q B b p D C L K : ℕ) (masks : List (Finset ParseSymbol))
    (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol) (T : Corpus) (s : NatState),
    (∀ G, Pool G R H q B b (schedule masks) name inv s.mem T →
      slot b T.size+4 ≤ p → p ≤ D → D ≤ L → L ≤ pos C p → pos C p ≤ K → K ≤ G →
      Spare p D C L K R H q B b masks name inv s.mem T) ∧
    (∀ (i x N M stride : ℕ) (handle : i<T.size),
      Spare p D C L K R H q B b masks name inv s.mem T →
      endAt D masks.length+3 ≤ L → L ≤ pos C p → pos C p+18*masks.length ≤ K → K ≤ q →
      Args p D C masks.length (name (.letter x)) N M stride x s →
      Space R q p D C masks.length N M stride x →
      Meta stride N name inv s.mem M (.letter x) masks → Dest (slot b i) D masks.length s →
      ∃ t, BEval R initializeWord s (36*masks.length+8) t ∧
        Spare p (endAt D masks.length+3) (C+18*masks.length) L K R H q B b masks name inv
          t.mem (T.set i [x] handle) ∧
        t.input=s.input ∧ t.output=s.output ∧
        ∀ j, 128 ≤ j → (j<slot b i ∨ slot b i+4≤j) →
          (j<D ∨ endAt D masks.length+3 ≤ j) →
          (j<pos C p ∨ pos C p+18*masks.length ≤ j) → t.mem j=s.mem j) ∧
    (∀ (i j : ℕ) (handle : i<T.size), j ≤ T.size →
      Pool p R H q B b (schedule masks) name inv s.mem T →
      s.mem 16=b → s.mem 17=j → s.mem 18=i →
      ∃ t, BEval R clone s 4 t ∧ Mirror (slot b j) (slot b i) 4 s t ∧
        Pool p R H q B b (schedule masks) name inv t.mem (T.set i (wordAt T j) handle) ∧
        (p ≤ D → Spare p D C L K R H q B b masks name inv s.mem T →
          Spare p D C L K R H q B b masks name inv t.mem (T.set i (wordAt T j) handle)))

end DynApproxIdx.Main.StringDrivers.Seed


