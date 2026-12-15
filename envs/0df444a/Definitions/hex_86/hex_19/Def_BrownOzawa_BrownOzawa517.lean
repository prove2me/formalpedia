-- Prove2me | Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517
-- name    : BrownOzawa_BrownOzawa517
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:23.429051+00:00
-- url     : https://prove2.me/theorems/8619ca41-bf2c-5340-b098-26932e0b037d
-- title:
--   Amenable actions of discrete groups
-- statement:
--   $\mathrm{Prob}(G)$ is the set of probability vectors in $\ell^1(G)$ with the $\ell^1$ metric, and $s.\mu$ is the left translate $(s.\mu)(t) = \mu(s^{-1} t)$. `AmenableAction G X` (for a group $G$ acting on a topological space $X$): for every finite $F \subseteq G$ and $\varepsilon > 0$ there is a norm-continuous $m : X \to \mathrm{Prob}(G)$ with $\|m(s \cdot x) - s.m(x)\|_1 < \varepsilon$ for all $s \in F$ and all $x \in X$. $\mathrm{Prob}(G)$ is the set of probability vectors in $\ell^1(G)$ with the $\ell^1$ metric, and $s.\mu$ is the left translate $(s.\mu)(t) = \mu(s^{-1} t)$. `HasCompactAmenableAction G`: $G$ acts by homeomorphisms on some nonempty compact Hausdorff space $Y$ (in the same universe as $G$) with `AmenableAction G Y`. `CompactRangeApprox G`: for every finite $F \subseteq G$ and $\varepsilon > 0$ there are $m : G \to \mathrm{Prob}(G)$ and a compact $K \subseteq \mathrm{Prob}(G)$ with $m(G) \subseteq K$ and $\|m(st) - s.m(t)\|_1 < \varepsilon$ for all $s \in F$, $t \in G$. `left s` is the extension of left translation by $s$ to $\beta G$, and `betaAction` (scoped) is the resulting action.
--
--   This covers the amenable-action part of Theorem 5.1.7: a discrete group acts amenably on some compact Hausdorff space if and only if it acts amenably on its Stone–Čech compactification $\beta G$, together with an equivalent criterion stated on $G$ itself. The clauses of Theorem 5.1.7 about exactness of C\*-algebras are not formalised here.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 5.1.7 (amenable-action conditions only). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 5.1.7 (amenable-action conditions)

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech

noncomputable section
namespace BrownOzawa517
universe u v
variable {G : Type u} [Group G]

abbrev L1 (G : Type u) := ↥(lp (fun _ : G => ℝ) 1)

/-- Probability measures on a discrete group with the ℓ¹ metric. -/
def Prob (G : Type u) := {p : L1 G // (∀ t, 0 ≤ p t) ∧ HasSum (fun t => p t) 1}

instance : MetricSpace (Prob G) := inferInstanceAs
  (MetricSpace {p : L1 G // (∀ t, 0 ≤ p t) ∧ HasSum (fun t => p t) 1})

def translate (s : G) (p : Prob G) : Prob G := by
  let e := Equiv.mulLeft s⁻¹
  have hp : 0 < (1 : ENNReal).toReal := by simp
  refine ⟨⟨fun t => p.val (e t), (memℓp_gen_iff hp).mpr
    (e.summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp p.val)))⟩,
    fun t => p.property.1 (e t), e.hasSum_iff.mpr p.property.2⟩

/-- Uniform approximate equivariance for continuous probability maps. -/
def AmenableAction (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X] :=
  ∀ F : Finset G, ∀ ε : ℝ, 0 < ε → ∃ m : X → Prob G, Continuous m ∧
    ∀ s ∈ F, ∀ x, dist (m (s • x)) (translate s (m x)) < ε

variable [TopologicalSpace G] [DiscreteTopology G]

def left (s : G) : StoneCech G → StoneCech G :=
  stoneCechExtend (continuous_of_discreteTopology
    (f := fun t : G => stoneCechUnit (s * t)))

@[simp] theorem left_unit (s t : G) : left s (stoneCechUnit t) = stoneCechUnit (s*t) :=
  stoneCechExtend_stoneCechUnit _ t

theorem continuous_left (s : G) : Continuous (left s) := continuous_stoneCechExtend _

scoped instance betaAction : MulAction G (StoneCech G) where
  smul := left
  one_smul := by
    have e : left (1 : G) = id := stoneCech_hom_ext (continuous_left _) continuous_id
      (by funext t; simp)
    exact fun x => congrFun e x
  mul_smul s t := by
    have e : left (s*t) = left s ∘ left t := stoneCech_hom_ext (continuous_left _)
      ((continuous_left s).comp (continuous_left t)) (by funext x; simp [mul_assoc])
    exact fun x => congrFun e x

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

def HasCompactAmenableAction (G : Type u) [Group G] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
    (_ : Nonempty Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y), AmenableAction G Y

/-- A criterion on G itself. Each approximating map has image inside
a compact subset of ℓ¹-probabilities, which can vary with F and ε. -/
def CompactRangeApprox (G : Type u) [Group G] : Prop :=
  ∀ F : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ (m : G → Prob G) (K : Set (Prob G)), IsCompact K ∧ (∀ t, m t ∈ K) ∧
      ∀ s ∈ F, ∀ t, dist (m (s*t)) (translate s (m t)) < ε

end BrownOzawa517
end


