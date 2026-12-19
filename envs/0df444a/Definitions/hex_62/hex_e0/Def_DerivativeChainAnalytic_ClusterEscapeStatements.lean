-- Prove2me | Definitions.hex_62.hex_e0.Def_DerivativeChainAnalytic_ClusterEscapeStatements
-- name    : DerivativeChainAnalytic_ClusterEscapeStatements
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-19T06:16:20.31248+00:00
-- url     : https://prove2.me/theorems/62e0735e-4189-5701-b754-b2299ba0f0ef
-- title:
--   Root paths, persistent clusters and escape quantities
-- statement:
--   **Setting.** Let $p\in\mathbb C[X]$, $c\in\mathbb C$, $\varepsilon,G\in\mathbb R$ and $k,r,J\in\mathbb N$. The *persistent cluster* hypothesis says that for every $d\le J$, counting multiplicity, $p^{(d)}$ has exactly $k-d$ roots with $|w-c|\le\varepsilon$ and exactly $r$ roots with $|w-c|>\varepsilon$, and the latter all satisfy $|w-c|\ge G$.
--
--   Start at $x$ and move through roots of $p^{(J-1)},p^{(J-2)},\dots,p$. From $z$, the next root $w$ of $P$ is chosen with probability proportional to $m_P(w)/|w-z|^2$, where $m_P$ is multiplicity (if $P(z)=0$ the path stays at $z$). Let $\mathbb P_{\mathrm{esc}}$ be the probability that the path is ever outside the disk $|w-c|\le\varepsilon$ during these $J$ steps.
--
--   The bundle defines the inner and outer roots, the separation and persistence conditions, the finite path space with its masses, $\mathbb P_{\mathrm{esc}}$, the expected length of the first edge leaving the disk, the expected total distance from the current point to the convex hull of the next inner roots before escape, and $H=\sum_{q=k-J+1}^kq^{-1}$.
-- source:
--   Derivative-chain formalization, Lean module ClusterEscape (October 2026).

import Mathlib
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
set_option autoImplicit false
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

noncomputable def innerRoots (P : ℂ[X]) (c : ℂ) (ε : ℝ) : Multiset ℂ :=
  P.roots.filter (fun w => ‖w-c‖ ≤ ε)

noncomputable def outerRoots (P : ℂ[X]) (c : ℂ) (ε : ℝ) : Multiset ℂ :=
  P.roots.filter (fun w => ε < ‖w-c‖)

def SeparatedRoots (P : ℂ[X]) (c : ℂ) (ε G : ℝ) : Prop :=
  ∀ w ∈ P.roots, ε < ‖w-c‖ → G ≤ ‖w-c‖

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

def RootTraces (P : ℕ → ℂ[X]) : ℕ → Type
  | 0 => Unit
  | n+1 => RootTraces P n × (P (n+1)).roots.toFinset

noncomputable instance rootTracesFintype (P : ℕ → ℂ[X]) (n : ℕ) : Fintype (RootTraces P n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih =>
    letI : Fintype (RootTraces P n) := ih
    change Fintype (RootTraces P n × (P (n+1)).roots.toFinset)
    infer_instance

noncomputable def tracePath (P : ℕ → ℂ[X]) (x : ℂ) : (n : ℕ) → RootTraces P n → Fin (n+1) → ℂ
  | 0,_ => fun _ => x
  | n+1,ij => Fin.snoc (tracePath P x n ij.1) (ij.2:ℂ)

noncomputable def traceMass (P : ℕ → ℂ[X]) (x : ℂ) : (n : ℕ) → RootTraces P n → ℝ
  | 0,_ => 1
  | n+1,ij => traceMass P x n ij.1 *
      DerivativeChain.rootProbability (P (n+1)) (tracePath P x n ij.1 (Fin.last n)) ij.2

def traceEscaped (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) : (n : ℕ) → RootTraces P n → Prop
  | 0,_ => ε < ‖x-c‖
  | n+1,ij => traceEscaped P x c ε n ij.1 ∨ ε < ‖(ij.2:ℂ)-c‖

noncomputable def escapeProbability (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ) : ℝ :=
  ∑ i : RootTraces P n, traceMass P x n i * (if traceEscaped P x c ε n i then 1 else 0)

noncomputable def firstExitEdgeCost (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) : (n : ℕ) → RootTraces P n → ℝ
  | 0,_ => 0
  | n+1,ij => firstExitEdgeCost P x c ε n ij.1 +
      if ¬traceEscaped P x c ε n ij.1 ∧ ε < ‖(ij.2:ℂ)-c‖
      then ‖(ij.2:ℂ)-tracePath P x n ij.1 (Fin.last n)‖ else 0

noncomputable def expectedFirstExitEdgeCost (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ) : ℝ :=
  ∑ i : RootTraces P n, traceMass P x n i * firstExitEdgeCost P x c ε n i

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
open scoped BigOperators
namespace DerivativeChainClusterEscape

noncomputable def clusterHarmonic (k J : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc (k-J+1) k, (((q:ℕ):ℝ))⁻¹

end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

def outwardRow (p : ℂ[X]) (J j : ℕ) : ℂ[X] := (Polynomial.derivative^[J-j]) p

def PersistentCluster (p : ℂ[X]) (c : ℂ) (ε G : ℝ) (k r J : ℕ) : Prop :=
  ∀ d≤J, (innerRoots ((Polynomial.derivative^[d]) p) c ε).card=k-d ∧
    (outerRoots ((Polynomial.derivative^[d]) p) c ε).card=r ∧
    SeparatedRoots ((Polynomial.derivative^[d]) p) c ε G

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

def predictableInterfaceCharge (P : ℕ→ℂ[X]) (x c : ℂ) (ε : ℝ) (J : ℕ) : ℝ :=
  ∑ j∈Finset.range J, ∑ i : RootTraces P j, traceMass P x j i *
    (if traceEscaped P x c ε j i then 0 else
      Metric.infDist (tracePath P x j i (Fin.last j))
        (convexHull ℝ ((innerRoots (P (j+1)) c ε).toFinset : Set ℂ)))

end
end DerivativeChainClusterEscape

end


