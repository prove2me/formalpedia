-- Prove2me | solution 1 for exists_orth_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:16.87028+00:00
-- url     : https://prove2.me/submissions/af6b7d68-2f25-4252-8fbe-64183c616547

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_90.hex_35.Thm_inner_weightLp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {V : Submodule ℝ (ℂ → ℝ)}
    (hV : V ≤ testFunctions (ball 0 1)) {j c : ℕ} (hVj : Module.finrank ℝ V = j) (hc : c < j)
    (e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) :
    ∃ (ψ : ℂ → ℝ) (hψV : ψ ∈ V), ψ ≠ 0 ∧ ∀ l < c, ⟪e l, weightLp hw (hV hψV)⟫_ℝ = 0 := by
  have hfd : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hint : ∀ (l : ℕ) (ψ : V),
      Integrable (fun x => e l x * (a x * (ψ : ℂ → ℝ) x)) (volume.restrict (ball (0 : ℂ) 1)) := fun l ψ =>
    (Lp.memLp (e l)).integrable_mul (memLp_weight_test hw (hV ψ.2))
  let L : V →ₗ[ℝ] (Fin c → ℝ) :=
    { toFun := fun ψ l => ∫ x in ball (0 : ℂ) 1, e l x * (a x * (ψ : ℂ → ℝ) x)
      map_add' := fun ψ φ => by
        funext l
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [← integral_add (hint l ψ) (hint l φ)]
        congr 1; funext x; ring
      map_smul' := fun r ψ => by
        funext l
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1; funext x; ring }
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [hVj]; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x.1, x.2, fun h => hx0 (Subtype.ext h), fun l hl => ?_⟩
  rw [inner_weightLp]
  exact congrFun (LinearMap.mem_ker.1 hx) ⟨l, hl⟩
