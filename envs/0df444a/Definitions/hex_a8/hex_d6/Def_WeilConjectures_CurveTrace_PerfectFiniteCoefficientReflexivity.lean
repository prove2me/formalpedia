-- Prove2me | Definitions.hex_a8.hex_d6.Def_WeilConjectures_CurveTrace_PerfectFiniteCoefficientReflexivity
-- name    : WeilConjectures_CurveTrace_PerfectFiniteCoefficientReflexivity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:34.285508+00:00
-- url     : https://prove2.me/theorems/a8d6b3bf-7d51-519e-a406-e1dd6fc68d76
-- title:
--   A finite $\mathbb Z/n$-module is reflexive
-- statement:
--   Let $n\neq0$ be a natural number and $M$ a finite $\mathbb Z/n$-module. Write $M^\vee=\operatorname{Hom}_{\mathbb Z/n}(M,\mathbb Z/n)$.
--
--   - `dualEvaluation`: the $\mathbb Z/n$-linear map $M\to(\mathbb Z/n)^{M^\vee}$ sending $m$ to the family $(c(m))_{c\in M^\vee}$.
--   - `dualEvaluation_injective`: this map is injective, that is, the linear forms on $M$ separate its points.
--   - `finite_reflexive`: $M$ is reflexive (`Module.IsReflexive`): the canonical map $M\to M^{\vee\vee}$ is bijective.
--
--   **Formalization Note.** $M$ is in `Type`, and finiteness is finiteness of the underlying set. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[NeZero n]` is not a hypothesis of `dualEvaluation`; `[Finite M]` is not a hypothesis of `dualEvaluation`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_66.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteGroupModules
import Definitions.hex_3e.hex_5a.Def_WeilConjectures_CurveTrace_PerfectZModInjective
set_option autoImplicit false

noncomputable section

namespace WeilConjectures.CurveTrace.FiniteCoefficients

variable (n : ℕ) [NeZero n] (M : Type) [AddCommGroup M] [Module (ZMod n) M] [Finite M]

def _root_.WeilConjectures.CurveTrace.FiniteCoefficients.dualEvaluation : M →ₗ[ZMod n] (Module.Dual (ZMod n) M → ZMod n) :=
  LinearMap.pi fun c => c

theorem _root_.WeilConjectures.CurveTrace.FiniteCoefficients.dualEvaluation_injective : Function.Injective (WeilConjectures.CurveTrace.FiniteCoefficients.dualEvaluation n M) := by
  apply (injective_iff_map_eq_zero _).2
  intro m hm
  by_contra hne
  obtain ⟨c, hc⟩ := WeilConjectures.CurveTrace.FiniteCoefficients.exists_linear_ne_zero n hne
  exact hc (congrFun hm c)

theorem _root_.WeilConjectures.CurveTrace.FiniteCoefficients.finite_reflexive : Module.IsReflexive (ZMod n) M := by
  classical
  letI : Finite (Module.Dual (ZMod n) M) :=
    Finite.of_injective DFunLike.coe (DFunLike.coe_injective)
  letI : Fintype (Module.Dual (ZMod n) M) := Fintype.ofFinite _
  let P := Module.Dual (ZMod n) M → ZMod n
  let i : M →ₗ[ZMod n] P := WeilConjectures.CurveTrace.FiniteCoefficients.dualEvaluation n M
  have hi : Function.Injective i := WeilConjectures.CurveTrace.FiniteCoefficients.dualEvaluation_injective n M
  letI : Module.Finite (ZMod n) P := inferInstanceAs (Module.Finite (ZMod n) (_ → ZMod n))
  letI : Module.Projective (ZMod n) P := inferInstanceAs (Module.Projective (ZMod n) (_ → ZMod n))
  constructor
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro m hm
    by_contra hne
    obtain ⟨c, hc⟩ := WeilConjectures.CurveTrace.FiniteCoefficients.exists_linear_ne_zero n hne
    exact hc (congrArg (fun f : Module.Dual (ZMod n) (Module.Dual (ZMod n) M) => f c) hm)
  · intro F
    let p : P := (Module.evalEquiv (ZMod n) P).symm (F.comp i.dualMap)
    have hp (f : P →ₗ[ZMod n] ZMod n) : f p = F (f.comp i) :=
      Module.apply_evalEquiv_symm_apply (ZMod n) P f (F.comp i.dualMap)
    have hp_mem : p ∈ LinearMap.range i := by
      by_contra hnot
      have hq : (LinearMap.range i).mkQ p ≠ 0 := by
        intro hz
        have hz' : p ∈ LinearMap.ker (LinearMap.range i).mkQ := hz
        rw [Submodule.ker_mkQ] at hz'
        exact hnot hz'
      obtain ⟨c, hc⟩ := WeilConjectures.CurveTrace.FiniteCoefficients.exists_linear_ne_zero n hq
      have hz : (c.comp (LinearMap.range i).mkQ).comp i = 0 := by
        ext m
        change c ((LinearMap.range i).mkQ (i m)) = 0
        have hm : (LinearMap.range i).mkQ (i m) = 0 := by
          change i m ∈ LinearMap.ker (LinearMap.range i).mkQ
          rw [Submodule.ker_mkQ]
          exact LinearMap.mem_range_self i m
        rw [hm, map_zero]
      exact hc ((hp (c.comp (LinearMap.range i).mkQ)).trans (by rw [hz, map_zero]))
    obtain ⟨m, hm⟩ := hp_mem
    refine ⟨m, ?_⟩
    apply LinearMap.ext
    intro c
    obtain ⟨f, hf⟩ := WeilConjectures.CurveTrace.FiniteCoefficients.extension n i hi c
    have hfi : f.comp i = c := LinearMap.ext hf
    change c m = F c
    calc
      c m = f (i m) := (hf m).symm
      _ = f p := congrArg f hm
      _ = F (f.comp i) := hp f
      _ = F c := congrArg F hfi

end WeilConjectures.CurveTrace.FiniteCoefficients

end


