-- Prove2me | Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
-- name    : BackreferenceMatching_OneUseNormalizer
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:39:39.354328+00:00
-- url     : https://prove2.me/theorems/81674f7f-e3be-57f8-8650-b5e42dc72f73
-- title:
--   The one-use backreference normalizer
-- statement:
--   The function $\operatorname{normalize}$ maps a backreference expression to one ordinary regular expression and a finite list of ABCBD branches. A read occurrence determines a prefix, the read variable, and a suffix. Each branch in turn singles out the last capture supplying that variable. The fallback regular expression handles both computations with zero reads and reads of variables still holding their initial empty word.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, Theorem 6 and Appendix B. https://arxiv.org/html/2605.07289v1#A2

import Definitions.hex_49.hex_54.Def_BackreferenceMatching_Languages

namespace BackreferenceMatching

variable {q : ℕ}

def zeroRegex : Expr q → Reg q
  | .zero | .read _ => .zero
  | .eps => .epsilon
  | .letter a => .char a
  | .alt e f => .plus (zeroRegex e) (zeroRegex f)
  | .seq e f => .comp (zeroRegex e) (zeroRegex f)
  | .star e => .star (zeroRegex e)
  | .capture _ e => zeroRegex e

structure ReadCut (q : ℕ) where
  before : Expr q
  name : ℕ
  afterPart : Reg q

def ReadCut.prepend (e : Expr q) (p : ReadCut q) : ReadCut q :=
  { p with before := .seq e p.before }

def ReadCut.append (f : Reg q) (p : ReadCut q) : ReadCut q :=
  { p with afterPart := .comp p.afterPart f }

def readCuts : Expr q → List (ReadCut q)
  | .zero | .eps | .letter _ | .star _ => []
  | .read x => [⟨.eps, x, .epsilon⟩]
  | .capture _ e => readCuts e
  | .alt e f => readCuts e ++ readCuts f
  | .seq e f => (readCuts e).map (ReadCut.append (zeroRegex f)) ++
      (readCuts f).map (ReadCut.prepend e)

/-- Zero-read paths which make no assignment to a given name. -/
def noWrite (x : ℕ) : Expr q → Reg q
  | .zero | .read _ => .zero
  | .eps => .epsilon
  | .letter a => .char a
  | .alt e f => .plus (noWrite x e) (noWrite x f)
  | .seq e f => .comp (noWrite x e) (noWrite x f)
  | .star e => .star (noWrite x e)
  | .capture y e => if y = x then .zero else noWrite x e

structure CaptureFrame (q : ℕ) where
  lead : Reg q
  saved : Reg q
  trail : Reg q

def CaptureFrame.prepend (r : Reg q) (p : CaptureFrame q) : CaptureFrame q :=
  {p with lead := .comp r p.lead}

def CaptureFrame.append (r : Reg q) (p : CaptureFrame q) : CaptureFrame q :=
  {p with trail := .comp p.trail r}

def starFrame (x : ℕ) (e : Expr q) (p : CaptureFrame q) : CaptureFrame q :=
  (p.prepend (zeroRegex e).star).append (noWrite x e).star

/-- The distinguished occurrence is the last completed capture of x. -/
def lastFrames (x : ℕ) : Expr q → List (CaptureFrame q)
  | .zero | .eps | .letter _ | .read _ => []
  | .capture y e => if y = x then [⟨.epsilon, zeroRegex e, .epsilon⟩] else lastFrames x e
  | .alt e f => lastFrames x e ++ lastFrames x f
  | .seq e f => (lastFrames x e).map (CaptureFrame.append (noWrite x f)) ++
      (lastFrames x f).map (CaptureFrame.prepend (zeroRegex e))
  | .star e => (lastFrames x e).map (starFrame x e)

def ReadCut.unwrittenCase (p : ReadCut q) : Reg q :=
  .comp (noWrite p.name p.before) p.afterPart

def ReadCut.branch (p : ReadCut q) (f : CaptureFrame q) : Branch q :=
  ⟨f.lead, f.saved, f.trail, p.afterPart⟩

def ReadCut.branches (p : ReadCut q) : List (Branch q) :=
  (lastFrames p.name p.before).map p.branch

def regularCases (base : Reg q) : List (ReadCut q) → Reg q
  | [] => base
  | c :: cs => .plus c.unwrittenCase (regularCases base cs)

/-- Finite normalization indexed by a read occurrence and its last supplying capture. -/
def normalize (e : Expr q) : NormalForm q :=
  ⟨regularCases (zeroRegex e) (readCuts e), (readCuts e).flatMap ReadCut.branches⟩

end BackreferenceMatching


