-- Prove2me | Definitions.hex_6d.hex_89.Def_HCLS_A1
-- name    : HCLS_A1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:12.666967+00:00
-- url     : https://prove2.me/theorems/6d89153a-43a1-5ea7-8b51-6f663a489e99
-- title:
--   HCLS library A1: structured programs and parameters
-- statement:
--   Library unit A1 for the hard-core local sampler: coin trees, structured statements compiled to the machine of the mission, their fuel-indexed tree semantics and expectations; and the rational parameters of the simplified algorithm (contraction constant, residual scale, accuracy targets, unfolding height and grid exponent) together with the rounded unfolding of the deletion computation tree.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Mathlib
import Definitions.hex_79.hex_80.Def_HardCoreLocalSampling_Local_Machine
import Definitions.hex_fa.hex_97.Def_HardCoreLocalSampling_Local_Params
import Definitions.hex_76.hex_a3.Def_HardCoreLocalSampling_Local_Instance

section
namespace HCLS
open HardCoreLocalSampling.Local

inductive CT (α : Type) where
  | leaf : α → CT α
  | node : CT α → CT α → CT α

namespace CT
variable {α β : Type}

def bind : CT α → (α → CT β) → CT β
  | leaf a, f => f a
  | node t e, f => node (bind t f) (bind e f)

def walk : CT α → (ℕ → Bool) → α × ℕ
  | leaf a, _ => (a, 0)
  | node t e, ω =>
      let r := if ω 0 then walk t (fun j => ω (j + 1)) else walk e (fun j => ω (j + 1))
      (r.1, r.2 + 1)

noncomputable def expect : CT α → (α → ENNReal) → ENNReal
  | leaf a, f => f a
  | node t e, f => (expect t f + expect e f) / 2

def All (p : α → Prop) : CT α → Prop
  | leaf a => p a
  | node t e => All p t ∧ All p e

end CT

inductive Cond where
  | ljeq (x y : ℕ)
  | ljlt (x y : ℕ)
  | ajz (x : ℕ)
  | ajeq (x y : ℕ)
  | ajlt (x y : ℕ)
  | njz (x : ℕ)
  | njlt (x y : ℕ)

namespace Cond

def instr : Cond → ℕ → Instr
  | ljeq x y, t => .ljeq x y t
  | ljlt x y, t => .ljlt x y t
  | ajz x, t => .ajz x t
  | ajeq x y, t => .ajeq x y t
  | ajlt x y, t => .ajlt x y t
  | njz x, t => .njz x t
  | njlt x y, t => .njlt x y t

def holds : Cond → Config → Bool
  | ljeq x y, c => decide (c.L x = c.L y)
  | ljlt x y, c => decide (c.L x < c.L y)
  | ajz x, c => decide (c.A x = 0)
  | ajeq x y, c => decide (c.A x = c.A y)
  | ajlt x y, c => decide (c.A x < c.A y)
  | njz x, c => decide (c.N x = 0)
  | njlt x y, c => decide (c.N x < c.N y)

def cw : Cond → Config → ℕ
  | ljeq _ _, _ => 1
  | ljlt _ _, _ => 1
  | ajz _, _ => 1
  | ajeq _ _, _ => 1
  | ajlt _ _, _ => 1
  | njz x, c => 1 + sz (c.N x)
  | njlt x y, c => 1 + sz (c.N x) + sz (c.N y)

def cb : Cond → Config → ℕ
  | ljeq x y, c => 1 + sz (c.L x) + sz (c.L y)
  | ljlt x y, c => 1 + sz (c.L x) + sz (c.L y)
  | ajz x, c => 1 + sz (c.A x)
  | ajeq x y, c => 1 + sz (c.A x) + sz (c.A y)
  | ajlt x y, c => 1 + sz (c.A x) + sz (c.A y)
  | njz x, c => 1 + sz (c.N x)
  | njlt x y, c => 1 + sz (c.N x) + sz (c.N y)

def after (C : Cond) (c : Config) : Config := c.charge (C.cw c) (C.cb c)

end Cond

def instrPlain : Instr → Bool
  | .ljeq .. => false
  | .ljlt .. => false
  | .ajz .. => false
  | .ajeq .. => false
  | .ajlt .. => false
  | .njz .. => false
  | .njlt .. => false
  | .neighbor .. => false
  | .jmp _ => false
  | .halt _ => false
  | _ => true

inductive Stmt where
  | skip
  | ins (i : Instr)
  | seq (s t : Stmt)
  | ite (c : Cond) (s t : Stmt)
  | loop (c : Cond) (s : Stmt)
  | nbr (d x i : ℕ) (s t : Stmt)

namespace Stmt

def WF : Stmt → Bool
  | skip => true
  | ins i => instrPlain i
  | seq s t => WF s && WF t
  | ite _ s t => WF s && WF t
  | loop _ s => WF s
  | nbr _ _ _ s t => WF s && WF t

def size : Stmt → ℕ
  | skip => 0
  | ins _ => 1
  | seq s t => size s + size t
  | ite _ s t => 2 + size s + size t
  | loop _ s => 3 + size s
  | nbr _ _ _ s t => 2 + size s + size t

def compile : Stmt → ℕ → List Instr
  | skip, _ => []
  | ins i, _ => [i]
  | seq s t, b => compile s b ++ compile t (b + size s)
  | ite C s t, b =>
      [C.instr (b + 2 + size t)] ++ compile t (b + 1) ++ [.jmp (b + 2 + size t + size s)] ++
        compile s (b + 2 + size t)
  | loop C s, b => [C.instr (b + 2), .jmp (b + 3 + size s)] ++ compile s (b + 2) ++ [.jmp b]
  | nbr d x i s t, b =>
      [.neighbor d x i (b + 2 + size s)] ++ compile s (b + 1) ++ [.jmp (b + 2 + size s + size t)] ++
        compile t (b + 2 + size s)

def seqs : List Stmt → Stmt
  | [] => skip
  | [s] => s
  | s :: l => seq s (seqs l)

end Stmt

inductive Res where
  | done (c : Config)
  | part (c : Config)

def Res.cfg : Res → Config
  | .done c => c
  | .part c => c

def jmpC (c : Config) : Config := c.charge 1 1

def nbrSome (d x i u : ℕ) (c : Config) : Config :=
  ({ c with L := Function.update c.L d u, query := c.query + 1 }).charge 1
    (1 + sz (c.L x) + sz (c.A i) + sz u)

def nbrNone (x i : ℕ) (c : Config) : Config :=
  ({ c with query := c.query + 1 }).charge 1 (1 + sz (c.L x) + sz (c.A i))

def onDone (k : Config → CT Res) : Res → CT Res
  | .done c => k c
  | .part c => .leaf (.part c)

def sem (O : Oracle) (ξ : ℕ → ℕ → Bool) : Stmt → ℕ → Config → CT Res
  | .skip, _, c => .leaf (.done c)
  | .ins i, _, c =>
      match i with
      | .flip d => .node (.leaf (.done (exec O (fun _ => true) ξ c (.flip d))))
          (.leaf (.done (exec O (fun _ => false) ξ c (.flip d))))
      | i => .leaf (.done (exec O (fun _ => false) ξ c i))
  | .seq s t, n, c => (sem O ξ s n c).bind (onDone fun c' => sem O ξ t n c')
  | .ite C s t, n, c =>
      if C.holds c then sem O ξ s n (C.after c)
      else (sem O ξ t n (C.after c)).bind (onDone fun c' => .leaf (.done (jmpC c')))
  | .loop _ _, 0, c => .leaf (.part c)
  | .loop C s, n + 1, c =>
      if C.holds c then
        (sem O ξ s (n + 1) (C.after c)).bind (onDone fun c' => sem O ξ (.loop C s) n (jmpC c'))
      else .leaf (.done (jmpC (C.after c)))
  | .nbr d x i s t, n, c =>
      match O.neighbor (c.L x) (c.A i) with
      | some u => (sem O ξ s n (nbrSome d x i u c)).bind (onDone fun c' => .leaf (.done (jmpC c')))
      | none => sem O ξ t n (nbrNone x i c)
termination_by s n => (n, sizeOf s)

noncomputable def E (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (n : ℕ) (f g : Config → ENNReal)
    (c : Config) : ENNReal :=
  (sem O ξ S n c).expect fun r => match r with
    | .done c' => f c'
    | .part c' => g c'

noncomputable def Ep (O : Oracle) (ξ : ℕ → ℕ → Bool) (S : Stmt) (f : Config → ENNReal)
    (c : Config) : ENNReal :=
  ⨆ n, E O ξ S n f 0 c

inductive DExec (O : Oracle) (ξ : ℕ → ℕ → Bool) : Stmt → Config → Config → Prop
  | skip (c : Config) : DExec O ξ .skip c c
  | ins (i : Instr) (c : Config) (hi : ∀ d, i ≠ .flip d) :
      DExec O ξ (.ins i) c (exec O (fun _ => false) ξ c i)
  | seq (s t : Stmt) (c c₁ c₂ : Config) : DExec O ξ s c c₁ → DExec O ξ t c₁ c₂ →
      DExec O ξ (.seq s t) c c₂
  | iteT (C : Cond) (s t : Stmt) (c c' : Config) : C.holds c = true →
      DExec O ξ s (C.after c) c' → DExec O ξ (.ite C s t) c c'
  | iteF (C : Cond) (s t : Stmt) (c c' : Config) : C.holds c = false →
      DExec O ξ t (C.after c) c' → DExec O ξ (.ite C s t) c (jmpC c')
  | loopT (C : Cond) (s : Stmt) (c c₁ c₂ : Config) : C.holds c = true →
      DExec O ξ s (C.after c) c₁ → DExec O ξ (.loop C s) (jmpC c₁) c₂ →
      DExec O ξ (.loop C s) c c₂
  | loopF (C : Cond) (s : Stmt) (c : Config) : C.holds c = false →
      DExec O ξ (.loop C s) c (jmpC (C.after c))
  | nbrS (d x i : ℕ) (s t : Stmt) (c c' : Config) (u : ℕ) :
      O.neighbor (c.L x) (c.A i) = some u → DExec O ξ s (nbrSome d x i u c) c' →
      DExec O ξ (.nbr d x i s t) c (jmpC c')
  | nbrN (d x i : ℕ) (s t : Stmt) (c c' : Config) :
      O.neighbor (c.L x) (c.A i) = none → DExec O ξ t (nbrNone x i c) c' →
      DExec O ξ (.nbr d x i s t) c c'

def mkProg (S : Stmt) (out : ℕ) : Program :=
  S.compile 0 ++ [.njz out (S.size + 2), .halt true, .halt false]

def tailW (out : ℕ) (c : Config) : ℕ := (1 + sz (c.N out)) + 1

def tailB (out : ℕ) (c : Config) : ℕ := (1 + sz (c.N out)) + 1

end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local

noncomputable def phi (t : ℝ) : ℝ := Real.arsinh (Real.sqrt t)

noncomputable def Gmap {d : ℕ} (lam : ℝ) (x : Fin d → ℝ) : ℝ := lam * ∏ i, (1 + x i)⁻¹

section Params
variable (Δ : ℕ) (lam : ℚ)

def lcQ : ℚ := criticalFugacity Δ

def rho2Q : ℚ := lam * (1 + lcQ Δ) / (lcQ Δ * (1 + lam))

def rhobQ : ℚ := (1 + rho2Q Δ lam) / 2

def gQ : ℚ := 1 - rhobQ Δ lam

def RloQ : ℚ := lam / (1 + lam) ^ Δ

def etaQ : ℚ := gQ Δ lam * RloQ Δ lam / (64 * Δ * (1 + lam))

def deltaQ : ℚ := gQ Δ lam * etaQ Δ lam * RloQ Δ lam / 8

def deltaYQ : ℚ := deltaQ Δ lam / (2 * (1 + 2 * lam))

def hP : ℕ := ⌈2 * (1 + lam) / (deltaYQ Δ lam * gQ Δ lam)⌉₊ + 1

def kP : ℕ := ⌈2 / (deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam)⌉₊ + 1

end Params

def roundNode (lam : ℚ) (k : ℕ) (rs : List ℕ) : ℕ :=
  (lam.num.toNat * 2 ^ (k * (rs.length + 1))) / (lam.den * (rs.map (fun r => 2 ^ k + r)).prod)

noncomputable def unfoldR {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (lam : ℚ)
    (k : ℕ) : ℕ → Finset V → V → ℕ
  | 0, _, _ => 0
  | h + 1, D, v => roundNode lam k ((childContexts G D v).map fun cu => unfoldR G lam k h cu.1 cu.2)

def scaleS (k r : ℕ) : ℕ := Nat.sqrt (4 * r * (2 ^ k + r))

section Local
variable (eta lam : ℚ) (k : ℕ)

def xQ (r : ℕ) : ℚ := eta * (scaleS k r : ℚ) / ((2 : ℚ) ^ k + r)

def RstarQ {d : ℕ} (rs : Fin d → ℕ) : ℚ := lam * ∏ i, (2 : ℚ) ^ k / ((2 : ℚ) ^ k + rs i)

def etaDQ (rs0 : ℕ) : ℚ := eta * (scaleS k rs0 : ℚ) / (2 : ℚ) ^ k

def c0Q {d : ℕ} (rs0 : ℕ) (rs : Fin d → ℕ) : ℚ :=
  (RstarQ lam k rs - (rs0 : ℚ) / (2 : ℚ) ^ k) / etaDQ eta k rs0

def c1Q {d : ℕ} (rs0 : ℕ) (rs : Fin d → ℕ) : ℚ := RstarQ lam k rs / etaDQ eta k rs0

def PtQ {d : ℕ} (rs0 : ℕ) (rs : Fin d → ℕ) : ℚ :=
  c1Q eta lam k rs0 rs * (∏ i, (1 - xQ eta k (rs i))⁻¹ - 1)

def offspringQ {d : ℕ} (rs0 : ℕ) (rs : Fin d → ℕ) : ℚ :=
  c1Q eta lam k rs0 rs * (∏ i, (1 - xQ eta k (rs i))⁻¹) *
    ∑ i, xQ eta k (rs i) / (1 - xQ eta k (rs i))

end Local

noncomputable def zOf (eta : ℚ) (k r : ℕ) (R : ℝ) : ℝ :=
  (R - (r : ℝ) / 2 ^ k) / (etaDQ eta k r : ℝ)

end HCLS

end


