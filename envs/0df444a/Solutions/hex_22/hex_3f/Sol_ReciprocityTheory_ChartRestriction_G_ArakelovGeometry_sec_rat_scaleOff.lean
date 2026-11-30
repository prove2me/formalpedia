-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.sec_rat_scaleOff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:09:18.745224+00:00
-- url     : https://prove2.me/submissions/fca9b031-2dbd-4835-9065-707b66abf9cb

import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo Polynomial
variable {Ω : Type*} [Field Ω] [CharZero Ω] {κ : Type*} [Finite κ] {D : ℕ}
theorem _root_.solution (x : κ → Ω) (e : Fin (D + 1) → κ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    sec ℚ (scaleOff e m x) n = sec ℚ x n  := by
  have key : ∀ (y z : κ → Ω) (q : κ → ℚ), (∀ i, y i = q i • z i) → sec ℚ y n ≤ sec ℚ z n := by
    intro y z q hq w hw
    unfold sec at hw ⊢
    obtain ⟨p, hp, rfl⟩ := hw
    refine ⟨MvPolynomial.aeval (fun i => MvPolynomial.C (q i) * MvPolynomial.X i) p, ?_, ?_⟩
    · have hp' : p.IsHomogeneous n := hp
      have h := hp'.aeval (n := 1) (fun i => (MvPolynomial.C (q i) * MvPolynomial.X i : MvPolynomial κ ℚ))
        (fun i => MvPolynomial.isHomogeneous_C_mul_X (q i) i)
      rwa [one_mul] at h
    · change MvPolynomial.aeval z (MvPolynomial.aeval (fun i => MvPolynomial.C (q i) * MvPolynomial.X i) p) = MvPolynomial.aeval y p
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      have : (fun i => MvPolynomial.aeval z (MvPolynomial.C (q i) * MvPolynomial.X i)) = y := by
        funext i; simp [hq i, Algebra.smul_def]
      rw [this]
  have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  classical
  apply le_antisymm
  · refine key _ _ (fun i => if i ∈ Set.range e then 1 else (m:ℚ)) fun i => ?_
    unfold scaleOff; split <;> simp [Algebra.smul_def]
  · refine key _ _ (fun i => if i ∈ Set.range e then 1 else (m:ℚ)⁻¹) fun i => ?_
    unfold scaleOff
    have : (m:Ω) ≠ 0 := by exact_mod_cast hm.ne'
    split <;> simp [Algebra.smul_def, this]
