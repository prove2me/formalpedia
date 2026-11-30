-- Prove2me | Definitions.hex_54.hex_df.Def_HCLS_B1
-- name    : HCLS_B1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:41.000455+00:00
-- url     : https://prove2.me/theorems/54df89ac-6394-5684-a45d-32f411d7738b
-- title:
--   HCLS library B1: machine layout and subroutine interfaces
-- statement:
--   Library unit B1 for the hard-core local sampler: register map and memory frame layout of the sampling program, the oracle-level residual neighbors and rounded unfolding, frame and insensitivity conditions, and the specifications of all subroutines (membership test, residual neighbors, unfolding, integer square root, node preparation, Bernoulli sampling, the signed factory, the root sampler and parameter initialization).
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_6d.hex_89.Def_HCLS_A1

section
namespace HCLS
open HardCoreLocalSampling.Local

abbrev rZ : ℕ := 0
abbrev rD : ℕ := 1
abbrev rA : ℕ := 2
abbrev rB : ℕ := 3
abbrev rK : ℕ := 4
abbrev rK2 : ℕ := 5
abbrev rH : ℕ := 6
abbrev rEN : ℕ := 7
abbrev rED : ℕ := 8
abbrev rFS : ℕ := 9
abbrev rOUT : ℕ := 13
abbrev rONE : ℕ := 14
abbrev rHm1 : ℕ := 15

abbrev bMemb : ℕ := 1
abbrev bResid : ℕ := 2
abbrev bUnf : ℕ := 3
abbrev bBern : ℕ := 4
abbrev bNode : ℕ := 5
abbrev bFac : ℕ := 8
abbrev bQ : ℕ := 9
abbrev bRoot : ℕ := 10
abbrev bInit : ℕ := 11
abbrev bMain : ℕ := 12
abbrev bSqrt : ℕ := 13

abbrev blk (b i : ℕ) : ℕ := 100 * b + i

def fsz (Δ : ℕ) : ℕ := 4 * Δ + 8

def fb (Δ j : ℕ) : ℕ := fsz Δ * j

abbrev oCur : ℕ := 1
abbrev oPh : ℕ := 2
abbrev oAcc : ℕ := 3
abbrev oOwn : ℕ := 4
abbrev oSown : ℕ := 5
abbrev oF6 : ℕ := 6
abbrev oF7 : ℕ := 7

def oR (i : ℕ) : ℕ := 8 + i

def oAl (Δ i : ℕ) : ℕ := 8 + Δ + i

def oS (Δ i : ℕ) : ℕ := 8 + 2 * Δ + i

def oX (Δ i : ℕ) : ℕ := 8 + 3 * Δ + i

section Frames
variable (Δ : ℕ) (c : Config) (j : ℕ)

def frV : ℕ := c.Lm (fb Δ j)
def frD : ℕ := c.Nm (fb Δ j)
def frCur : ℕ := c.Nm (fb Δ j + oCur)
def frOwn : ℕ := c.Nm (fb Δ j + oOwn)
def frSown : ℕ := c.Nm (fb Δ j + oSown)
def frUs : List ℕ := (List.range (frD Δ c j)).map fun i => c.Lm (fb Δ j + 1 + i)
def frRs : List ℕ := (List.range (frD Δ c j)).map fun i => c.Nm (fb Δ j + oR i)
def frAl : List ℕ := (List.range (frD Δ c j)).map fun i => c.Nm (fb Δ j + oAl Δ i)
def frSs : List ℕ := (List.range (frD Δ c j)).map fun i => c.Nm (fb Δ j + oS Δ i)

def frCtx : List ℕ :=
  if frCur Δ c j = 0 then [] else
    frV Δ c j :: (List.range (frCur Δ c j - 1)).map fun i => c.Lm (fb Δ j + 1 + i)

def ctxOf (t : ℕ) : List ℕ := (List.range t).flatMap (frCtx Δ c)

end Frames

def adjO (O : Oracle) (B x : ℕ) : List ℕ :=
  ((List.range B).map (O.neighbor x)).takeWhile Option.isSome |>.filterMap id

def pinDelO (O : Oracle) (Δ u : ℕ) : Bool :=
  O.pin u != 2 || (adjO O (Δ + 1) u).any fun w => O.pin w == 1

def deletedO (O : Oracle) (Δ : ℕ) (labs : List ℕ) (u : ℕ) : Bool :=
  labs.contains u || pinDelO O Δ u

def residO (O : Oracle) (Δ : ℕ) (labs : List ℕ) (x : ℕ) : List ℕ :=
  ((adjO O (Δ + 1) x).filter fun w => !deletedO O Δ labs w).mergeSort (· ≤ ·)

def childrenO (O : Oracle) (Δ : ℕ) (labs : List ℕ) (x : ℕ) : List (List ℕ × ℕ) :=
  let us := residO O Δ labs x
  (List.range us.length).map fun i => (labs ++ x :: us.take i, us.getD i 0)

def unfoldO (O : Oracle) (Δ : ℕ) (lam : ℚ) (k : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | H + 1, labs, x =>
      roundNode lam k ((childrenO O Δ labs x).map fun cu => unfoldO O Δ lam k H cu.1 cu.2)

noncomputable def ctxD (I : LocalInstance) (labs : List ℕ) : Finset I.vertices := by
  classical
  exact I.pinDeleted ∪ Finset.univ.filter fun x => x.val ∈ labs

def OracleOK (O : Oracle) (Δ lb : ℕ) : Prop :=
  (∀ x i, O.neighbor x i = none → O.neighbor x (i + 1) = none) ∧
  (∀ x, O.neighbor x Δ = none) ∧
  (∀ x i w, O.neighbor x i = some w → Nat.size w ≤ lb) ∧
  (∀ x, O.pin x ≤ 2)

def LabOK (lb : ℕ) (c : Config) : Prop :=
  (∀ i, Nat.size (c.L i) ≤ lb) ∧ (∀ a, Nat.size (c.Lm a) ≤ lb)

def etaN (Δ a b : ℕ) : ℕ := (b * (Δ - 1) ^ (Δ - 1) - a * (Δ - 2) ^ Δ) * (a * b ^ (Δ - 1)) * b
def etaD (Δ a b : ℕ) : ℕ := (2 * (Δ - 1) ^ (Δ - 1) * (a + b)) * (a + b) ^ Δ * (64 * Δ * (a + b))

def ParamsOK (Δ : ℕ) (lam : ℚ) (c : Config) : Prop :=
  c.N rZ = 0 ∧ c.N rONE = 1 ∧ c.N rD = Δ ∧ c.N rA = lam.num.toNat ∧ c.N rB = lam.den ∧
  c.N rK = kP Δ lam ∧ c.N rK2 = 2 ^ kP Δ lam ∧ c.N rH = hP Δ lam ∧ c.N rHm1 = hP Δ lam - 1 ∧
  c.N rEN = etaN Δ lam.num.toNat lam.den ∧ c.N rED = etaD Δ lam.num.toNat lam.den ∧
  c.N rFS = fsz Δ

def maxR (Δ : ℕ) (lam : ℚ) : ℕ := lam.num.toNat * 2 ^ kP Δ lam

def RegFrame (bs glob : List ℕ) (c c' : Config) : Prop :=
  (∀ i, i / 100 ∉ bs → i ∉ glob → c'.N i = c.N i) ∧
  (∀ i, i / 100 ∉ bs → c'.L i = c.L i ∧ c'.A i = c.A i) ∧ c'.result = c.result

def MemBelow (lo : ℕ) (c c' : Config) : Prop :=
  ∀ a, a < lo → c'.Lm a = c.Lm a ∧ c'.Nm a = c.Nm a ∧ c'.Am a = c.Am a

def MemEq (c c' : Config) : Prop := c'.Lm = c.Lm ∧ c'.Nm = c.Nm ∧ c'.Am = c.Am

def Agr (bs outs : List ℕ) (lo : ℕ) (c₁ c₂ : Config) : Prop :=
  (∀ i, (i / 100 ∉ bs ∨ i ∈ outs) → c₁.N i = c₂.N i) ∧
  (∀ i, i / 100 ∉ bs → c₁.L i = c₂.L i ∧ c₁.A i = c₂.A i) ∧
  (∀ a, a < lo → c₁.Lm a = c₂.Lm a ∧ c₁.Nm a = c₂.Nm a ∧ c₁.Am a = c₂.Am a)

def Insens (bs outs : List ℕ) (lo : ℕ) (f : Config → ENNReal) : Prop :=
  ∀ c₁ c₂, Agr bs outs lo c₁ c₂ → f c₁ = f c₂

def setN (c : Config) (r v : ℕ) : Config := { c with N := Function.update c.N r v }

def AllDone (p : Config → Prop) (T : CT Res) : Prop :=
  T.All fun r => match r with
    | .done c' => p c'
    | .part _ => True

end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local

def DCost (c c' : Config) (Kw Kb : ℕ) : Prop := c'.word ≤ c.word + Kw ∧ c'.bit ≤ c.bit + Kb

def CostBound (O : Oracle) (S : Stmt) (c : Config) (Kw Kb : ℕ) : Prop :=
  ∀ n, E O noExt S n (fun x => (x.word : ENNReal)) (fun x => (x.word : ENNReal)) c ≤
      ((c.word + Kw : ℕ) : ENNReal) ∧
    E O noExt S n (fun x => (x.bit : ENNReal)) (fun x => (x.bit : ENNReal)) c ≤
      ((c.bit + Kb : ℕ) : ENNReal)

def locQ (a b k EN ED r0 S0 : ℕ) (rs Ss : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let K := 2 ^ k
  let P1 := (rs.map (K + ·)).prod
  let N1 := a * K ^ (rs.length + 1) * ED
  let N2 := b * P1 * r0 * ED
  let Den := b * P1 * EN * S0
  let Pd := (rs.map fun r => ED * (K + r)).prod
  let Pm := (List.zipWith (fun r S => ED * (K + r) - EN * S) rs Ss).prod
  let T1 := ((N1 - N2) + (N2 - N1)) * Pm
  (if N2 ≤ N1 then 1 else 0, T1, T1 + N1 * (Pd - Pm), Den * Pm)

def MembSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∃ K : ℕ,
    ∀ (O : Oracle) (lb : ℕ) (c : Config),
      OracleOK O Δ lb → LabOK lb c → ParamsOK Δ lam c →
      (∀ j < c.N (blk bMemb 0), frCur Δ c j ≤ Δ + 1) →
      ∃ c', DExec O noExt S c c' ∧ RegFrame [bMemb] [] c c' ∧ MemEq c c' ∧
        c'.N (blk bMemb 1) =
          (if deletedO O Δ (ctxOf Δ c (c.N (blk bMemb 0))) (c.L (blk bMemb 0)) then 1 else 0) ∧
        DCost c c' (K * (c.N (blk bMemb 0) + 1) ^ 2) (K * (lb + 1) * (c.N (blk bMemb 0) + 1) ^ 2)

def ResidSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∃ K : ℕ,
    ∀ (O : Oracle) (lb : ℕ) (c : Config),
      OracleOK O Δ lb → LabOK lb c → ParamsOK Δ lam c →
      let j := c.N (blk bResid 0)
      let us := residO O Δ (ctxOf Δ c j) (frV Δ c j)
      (∀ j' < j, frCur Δ c j' ≤ Δ + 1) →
      ∃ c', DExec O noExt S c c' ∧ RegFrame [bResid, bMemb] [] c c' ∧
        c'.Nm = Function.update c.Nm (fb Δ j) us.length ∧ c'.Am = c.Am ∧
        (∀ a, (a ≤ fb Δ j ∨ fb Δ j + 1 + Δ ≤ a) → c'.Lm a = c.Lm a) ∧
        frUs Δ c' j = us ∧
        DCost c c' (K * (j + 1) ^ 2) (K * (lb + 1) * (j + 1) ^ 2)

def UnfSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∃ K : ℕ,
    ∀ (O : Oracle) (lb : ℕ) (c : Config),
      OracleOK O Δ lb → LabOK lb c → ParamsOK Δ lam c →
      let j := c.N (blk bUnf 0)
      c.N (blk bUnf 1) ≤ hP Δ lam → (∀ j' < j, frCur Δ c j' ≤ Δ + 1) →
      ∃ c', DExec O noExt S c c' ∧ RegFrame [bUnf, bResid, bMemb] [] c c' ∧
        MemBelow (fb Δ j) c c' ∧
        c'.N (blk bUnf 2) =
          unfoldO O Δ lam (kP Δ lam) (c.N (blk bUnf 1)) (ctxOf Δ c j) (c.L (blk bUnf 0)) ∧
        DCost c c' (K * (j + 1) ^ 2) (K * (lb + 1) * (j + 1) ^ 2)

def SqrtSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∃ C : ℕ → ℕ, Monotone C ∧ ∀ (O : Oracle) (c : Config),
    ∃ c', DExec O noExt S c c' ∧ RegFrame [bSqrt] [] c c' ∧ MemEq c c' ∧
      c'.N (blk bSqrt 1) = Nat.sqrt (c.N (blk bSqrt 0)) ∧
      DCost c c' (C (c.N (blk bSqrt 0))) (C (c.N (blk bSqrt 0)))

def bsNode : List ℕ := [bNode, bUnf, bResid, bMemb, bSqrt]

def NodeSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∃ K : ℕ,
    ∀ (O : Oracle) (lb : ℕ) (c : Config),
      OracleOK O Δ lb → LabOK lb c → ParamsOK Δ lam c →
      let j := c.N (blk bNode 0)
      let k := kP Δ lam
      let L := ctxOf Δ c j
      let v := frV Δ c j
      let us := residO O Δ L v
      let rs := (childrenO O Δ L v).map fun cu => unfoldO O Δ lam k (hP Δ lam) cu.1 cu.2
      let Ss := rs.map (scaleS k)
      (∀ j' < j, frCur Δ c j' ≤ Δ + 1) →
      frOwn Δ c j ≤ maxR Δ lam → frSown Δ c j = scaleS k (frOwn Δ c j) →
      ∃ c', DExec O noExt S c c' ∧ RegFrame bsNode [] c c' ∧ MemBelow (fb Δ j) c c' ∧
        frV Δ c' j = v ∧ frUs Δ c' j = us ∧ frRs Δ c' j = rs ∧ frSs Δ c' j = Ss ∧
        frCur Δ c' j = 0 ∧
        (∀ o, 2 ≤ o → o < 8 → c'.Nm (fb Δ j + o) = c.Nm (fb Δ j + o)) ∧
        (∀ i < Δ, c'.Nm (fb Δ j + oAl Δ i) = c.Nm (fb Δ j + oAl Δ i)) ∧
        (c'.N (blk bNode 1), c'.N (blk bNode 2), c'.N (blk bNode 3), c'.N (blk bNode 4)) =
          locQ lam.num.toNat lam.den k (etaN Δ lam.num.toNat lam.den)
            (etaD Δ lam.num.toNat lam.den) (frOwn Δ c j) (frSown Δ c j) rs Ss ∧
        DCost c c' (K * (j + 1) ^ 2) (K * (lb + 1) * (j + 1) ^ 2)

def BernSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∃ C : ℕ → ℕ, Monotone C ∧ ∀ (O : Oracle) (c : Config),
    c.N (blk bBern 0) ≤ c.N (blk bBern 1) → 0 < c.N (blk bBern 1) →
    (∀ n, AllDone (fun c' => RegFrame [bBern] [] c c' ∧ MemEq c c' ∧ c'.N (blk bBern 2) ≤ 1)
      (sem O noExt S n c)) ∧
    (∀ (lo : ℕ) (f : Config → ENNReal), Insens [bBern] [blk bBern 2] lo f →
      Ep O noExt S f c ≤
        (c.N (blk bBern 0) : ENNReal) / (c.N (blk bBern 1) : ENNReal) *
            f (setN c (blk bBern 2) 1) +
          ((c.N (blk bBern 1) - c.N (blk bBern 0) : ℕ) : ENNReal) / (c.N (blk bBern 1) : ENNReal) *
            f (setN c (blk bBern 2) 0)) ∧
    CostBound O S c (C (c.N (blk bBern 1))) (C (c.N (blk bBern 1)))

def bsFac : List ℕ := [bFac, bNode, bBern, bUnf, bResid, bMemb, bSqrt]

def FacSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∃ K : ℕ,
    ∀ (I : LocalInstance) (lb : ℕ) (c : Config) (hu : c.L (blk bFac 0) ∈ I.vertices),
      ValidInput I Δ → OracleOK I.oracle Δ lb → LabOK lb c → ParamsOK Δ lam c →
      let j := c.N (blk bFac 0)
      let r := c.N (blk bFac 1)
      let D := ctxD I (ctxOf Δ c j)
      let u : I.vertices := ⟨c.L (blk bFac 0), hu⟩
      let z := zOf (etaQ Δ lam) (kP Δ lam) r (deletionOdds I.graph (lam : ℝ) D u)
      (∀ j' < j, frCur Δ c j' ≤ Δ + 1) →
      u ∉ D → residualDegree I.graph D u ≤ Δ - 1 →
      r = unfoldR I.graph lam (kP Δ lam) (hP Δ lam) D u →
      c.N (blk bFac 2) = scaleS (kP Δ lam) r →
      (∀ n, AllDone (fun c' => RegFrame bsFac [] c c' ∧ MemBelow (fb Δ j) c c' ∧
        c'.N (blk bFac 3) ≤ 1) (sem I.oracle noExt S n c)) ∧
      (∀ f : Config → ENNReal, Insens bsFac [blk bFac 3] (fb Δ j) f →
        Ep I.oracle noExt S f c ≤
          ENNReal.ofReal ((1 + z) / 2) * f (setN c (blk bFac 3) 1) +
            ENNReal.ofReal ((1 - z) / 2) * f (setN c (blk bFac 3) 0)) ∧
      CostBound I.oracle S c (K * (j + 1) ^ 2) (K * (lb + 1) * (j + 1) ^ 2)

def bsRoot : List ℕ := [bRoot, bQ, bFac, bNode, bBern, bUnf, bResid, bMemb, bSqrt]

def RootSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∃ K : ℕ,
    ∀ (I : LocalInstance) (lb : ℕ) (c : Config) (hv : c.Lm 0 ∈ I.vertices),
      ValidInput I Δ → OracleOK I.oracle Δ lb → LabOK lb c → ParamsOK Δ lam c →
      (⟨c.Lm 0, hv⟩ : I.vertices) ∉ I.pinDeleted →
      let R := deletionOdds I.graph (lam : ℝ) I.pinDeleted ⟨c.Lm 0, hv⟩
      (∀ n, AllDone (fun c' => RegFrame bsRoot [] c c' ∧ c'.N (blk bRoot 1) ≤ 1)
        (sem I.oracle noExt S n c)) ∧
      (∀ f : Config → ENNReal, Insens bsRoot [blk bRoot 1] 0 f →
        Ep I.oracle noExt S f c ≤
          ENNReal.ofReal (1 / (1 + R)) * f (setN c (blk bRoot 1) 1) +
            ENNReal.ofReal (R / (1 + R)) * f (setN c (blk bRoot 1) 0)) ∧
      CostBound I.oracle S c K (K * (lb + 1))

def initGlob : List ℕ := [rZ, rK, rK2, rH, rEN, rED, rFS, rONE, rHm1]

def InitSpec (S : Stmt) : Prop :=
  S.WF = true ∧ ∀ (Δ : ℕ) (lam : ℚ), Standing Δ lam → ∃ K : ℕ, ∀ (O : Oracle) (c : Config),
    c.N rD = Δ → c.N rA = lam.num.toNat → c.N rB = lam.den →
    ∃ c', DExec O noExt S c c' ∧ ParamsOK Δ lam c' ∧ RegFrame [bInit] initGlob c c' ∧
      MemEq c c' ∧ DCost c c' K K

end HCLS

end


