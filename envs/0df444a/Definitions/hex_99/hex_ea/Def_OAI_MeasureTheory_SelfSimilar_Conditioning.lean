-- Prove2me | Definitions.hex_99.hex_ea.Def_OAI_MeasureTheory_SelfSimilar_Conditioning
-- name    : OAI_MeasureTheory_SelfSimilar_Conditioning
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T03:29:18.91887+00:00
-- url     : https://prove2.me/theorems/99eac0cd-ca8e-4a1c-8909-c73429bae84c
-- title:
--   Conditioning on a tag and the induced finite laws
-- statement:
--   These notions belong to a formal proof of the dimension formula for self-similar measures on the line. Let $f_i(x)=r_ix+b_i$ with $0<|r_i|<1$ and weights $w_i>0$ summing to $1$, and let $\mu=\sum_iw_i\,(f_i)_*\mu$ be the self-similar probability measure. The formula states $\underline{\dim}_H\mu=\min(1,h/\chi)$. Here $h$ is the entropy rate of the random walk on composed affine maps, with exact overlaps allowed, $\chi=-\sum_iw_i\log_2|r_i|$ is the Lyapunov exponent, and $\underline{\dim}_H\mu$ is the infimum of $\dim_HE$ over sets of positive measure. The proof identifies the dimension with an exponent of the symbolic coding, compares entropies of $\mu$ on dyadic grids, and rules out a strict gap by an entropy-increase argument for convolutions.
--
--   1. **Laws of observables.** For positive weights on a finite set summing to $1$ and a real observable $f$, the finite law of $f$; its grid entropy is the entropy of $\lfloor f/\rho\rfloor$.
--   2. **Fibres and posteriors.** For a tag map, the fibre of $a$ (elements with the same tag), its mass, and the posterior
--   $$
--   p(v\mid a)=\frac{p(v)}{p(\mathrm{fiber}(a))}\,[\mathrm{tag}(v)=\mathrm{tag}(a)],
--   $$
--   which is nonnegative and sums to $1$.
--   3. **Conditional law.** The finite law of $f$ under the posterior on the fibre of $a$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/Conditioning.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/SelfSimilar/Conditioning.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SelfSimilar mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_8d.hex_be.Def_SelfSimilar
import Definitions.hex_ea.hex_a1.Def_OAI_MeasureTheory_SelfSimilar_Basic
import Definitions.hex_46.hex_f6.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy
import Definitions.hex_05.hex_3b.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution
import Definitions.hex_f0.hex_16.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy
import Definitions.hex_53.hex_8f.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid
import Definitions.hex_9c.hex_5a.Def_OAI_MeasureTheory_SelfSimilar_Boundary
import Definitions.hex_94.hex_34.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain
import Definitions.hex_3e.hex_ec.Def_OAI_MeasureTheory_SelfSimilar_FairPairs
import Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
import Definitions.hex_d3.hex_09.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling
import Definitions.hex_66.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement
import Definitions.hex_1d.hex_7e.Def_OAI_MeasureTheory_SelfSimilar_SumsetBound
import Definitions.hex_22.hex_e4.Def_OAI_MeasureTheory_SelfSimilar_WordTypes
import Definitions.hex_e7.hex_82.Def_OAI_MeasureTheory_SelfSimilar_DigitSumset
import Definitions.hex_64.hex_a6.Def_OAI_MeasureTheory_SelfSimilar_Bernoulli
import Definitions.hex_0c.hex_5d.Def_OAI_MeasureTheory_SelfSimilar_Coding
import Definitions.hex_aa.hex_f4.Def_OAI_MeasureTheory_SelfSimilar_InvariantLaw
import Definitions.hex_db.hex_23.Def_OAI_MeasureTheory_SelfSimilar_BallRatios
import Definitions.hex_ff.hex_ac.Def_OAI_MeasureTheory_SelfSimilar_BallIntegrability
import Definitions.hex_f3.hex_76.Def_OAI_MeasureTheory_SelfSimilar_CodingIntegrals
import Definitions.hex_97.hex_f4.Def_OAI_MeasureTheory_SelfSimilar_ErgodicAverages
import Definitions.hex_75.hex_03.Def_OAI_MeasureTheory_SelfSimilar_TriangularAverages
import Definitions.hex_10.hex_35.Def_OAI_MeasureTheory_SelfSimilar_BallLimits
import Definitions.hex_54.hex_cc.Def_OAI_MeasureTheory_SelfSimilar_RadiusGrowth
import Definitions.hex_3c.hex_05.Def_OAI_MeasureTheory_SelfSimilar_RadialLimit
import Definitions.hex_e1.hex_4e.Def_OAI_MeasureTheory_SelfSimilar_ExactDimension
import Definitions.hex_45.hex_d0.Def_OAI_MeasureTheory_SelfSimilar_UpperBound

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

universe uα uβ

namespace EntropyRateDimension.FairPairs
open MeasureTheory FiniteEntropy
open scoped BigOperators ENNReal

noncomputable def Law.ofObservable {α : Type uα} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 < p a) (hp1 : ∑ a ∈ s, p a=1) (f : α → ℝ) : Law := by
  classical
  exact ⟨s.image f, mass s p f, by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.sum_pos' (fun a ha => (hp a (Finset.mem_filter.mp ha).1).le)
      ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩,hp a ha⟩,
    (mass_sum s p f).trans hp1⟩

@[simp] theorem Law.ofObservable_support {α : Type uα} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 < p a) (hp1 : ∑ a ∈ s, p a=1) (f : α → ℝ) :
    (Law.ofObservable s p hp hp1 f).support=s.image f := rfl

@[simp] theorem Law.ofObservable_prob {α : Type uα} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 < p a) (hp1 : ∑ a ∈ s, p a=1) (f : α → ℝ) :
    (Law.ofObservable s p hp hp1 f).prob=mass s p f := rfl

@[simp] theorem Law.ofObservable_entropy {α : Type uα} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 < p a) (hp1 : ∑ a ∈ s, p a=1) (f : α → ℝ) :
    (Law.ofObservable s p hp hp1 f).shannonEntropy=observableEntropy s p f/Real.log 2 := rfl

@[simp] theorem Law.ofObservable_gridEntropy {α : Type uα} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 < p a) (hp1 : ∑ a ∈ s, p a=1) (f : α → ℝ) (ρ : ℝ) :
    (Law.ofObservable s p hp hp1 f).gridEntropy ρ=
      observableEntropy s p (fun a => ⌊f a/ρ⌋)/Real.log 2 := by
  classical
  unfold Law.gridEntropy
  change observableEntropy (s.image f) (mass s p f) (fun x => ⌊x/ρ⌋)/_=_
  rw [← observableEntropy_comp]
  rfl

end EntropyRateDimension.FairPairs

namespace EntropyRateDimension.FiniteCondition
open FiniteEntropy FairPairs MeasureTheory
open scoped BigOperators ENNReal
variable {α : Type uα} {β : Type uβ} [Fintype α] [DecidableEq β]

noncomputable def fiber (tag : α → β) (a : α) : Finset α :=
  Finset.univ.filter (fun v => tag v=tag a)

noncomputable def mass (p : α → ℝ) (tag : α → β) (a : α) : ℝ :=
  ∑ v ∈ fiber tag a, p v

theorem mass_pos (p : α → ℝ) (hp : ∀ a, 0 < p a) (tag : α → β) (a : α) :
    0 < mass p tag a := by
  classical
  exact Finset.sum_pos' (fun v _ => (hp v).le) ⟨a,by simp [fiber],hp a⟩

noncomputable def posterior (p : α → ℝ) (tag : α → β) (a v : α) : ℝ :=
  if tag v=tag a then p v/mass p tag a else 0

theorem posterior_nonneg (p : α → ℝ) (hp : ∀ a, 0 < p a) (tag : α → β) (a v : α) :
    0 ≤ posterior p tag a v := by
  unfold posterior
  split_ifs
  · exact (div_pos (hp v) (mass_pos p hp tag a)).le
  · rfl

theorem posterior_sum (p : α → ℝ) (hp : ∀ a, 0 < p a) (tag : α → β) (a : α) :
    ∑ v, posterior p tag a v=1 := by
  classical
  simp only [posterior,← Finset.sum_filter,← Finset.sum_div]
  change mass p tag a / mass p tag a=1
  exact div_self (mass_pos p hp tag a).ne'

theorem fiber_normalized_sum (p : α → ℝ) (hp : ∀ a, 0 < p a) (tag : α → β) (a : α) :
    ∑ v ∈ fiber tag a, p v/mass p tag a=1 := by
  rw [← Finset.sum_div]
  exact div_self (mass_pos p hp tag a).ne'

noncomputable def law (p : α → ℝ) (hp : ∀ a, 0 < p a) (tag : α → β) (a : α) (f : α → ℝ) : Law :=
  Law.ofObservable (fiber tag a) (fun v => p v/mass p tag a)
    (fun v _ => div_pos (hp v) (mass_pos p hp tag a)) (fiber_normalized_sum p hp tag a) f

end EntropyRateDimension.FiniteCondition

end OAI


