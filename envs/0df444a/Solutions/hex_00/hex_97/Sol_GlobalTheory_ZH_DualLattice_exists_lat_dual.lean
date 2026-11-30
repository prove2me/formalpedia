-- Prove2me | solution 1 for GlobalTheory.ZH.DualLattice.exists_lat_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:38:13.680416+00:00
-- url     : https://prove2.me/submissions/4294bf64-f006-40af-b3e6-dceffbd7f6b7

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Theorems.hex_b9.hex_69.Thm_GlobalTheory_ZH_DualLattice_dotDual_span_rows
import Theorems.hex_96.hex_d9.Thm_GlobalTheory_ZH_DualLattice_span_eq_span_minor
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_ZH_DualLattice_smul_mul_smul_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
namespace GlobalTheory.ZH.DualLattice
section Algebra
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
open Classical in
open Matrix in
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J] in
private theorem mem_dotDual_iff' (N : Submodule S (J → Ω)) (v : J → Ω) :
    v ∈ _root_.GlobalTheory.ZH.DualLattice.dotDual S N ↔ ∀ w ∈ N, w ⬝ᵥ v ∈ S :=
  Iff.rfl
variable [DecidableEq J]
end Algebra
end GlobalTheory.ZH.DualLattice
end
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix
namespace GlobalTheory.ZH.DualLattice
namespace _root_.GlobalTheory.ZH.DualLattice
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω]
    [Algebra o Ω] (M : _root_.GlobalTheory.ZH.RatModel o Ω) (J : Type) [Fintype J]
    [DecidableEq J] (n : ℕ) (g : Fin n → J → Ω) (θ : M.Z → Ω),
    (∀ z, θ z ≠ 0 ∧ ∃ W : M.Z.Opens, z ∈ W ∧ ∀ x ∈ W,
      θ z / θ x ∈ M.O x ∧
        θ x / θ z ∈ M.O x) →
    M.HasDiv
      (fun k : J → Fin n => Matrix.det (Matrix.of fun i j => g (k i) j)) →
    ∃ EE : M.Lat J, ∀ z (w : J → Ω),
      w ∈ Submodule.span (M.O z)
          (Set.range fun k j => g k j / θ z) ↔
        ∀ v ∈ EE.E z, w ⬝ᵥ v ∈ M.O z := by
  intro o Ω _ _ _ M J _ _ n g θ hθ hdiv
  have key : ∀ (z x : M.Z) (k : J → Fin n),
      M.Div
        (fun k : J → Fin n => Matrix.det (Matrix.of fun i j => g (k i) j)) k x →
      θ z / θ x ∈ M.O x →
      θ x / θ z ∈ M.O x →
      Submodule.span (M.O x) (Set.range fun m j => g m j / θ x) =
          Submodule.span (M.O x)
            (Set.range ((θ z)⁻¹ • Matrix.of fun i j => g (k i) j : Matrix J J Ω)) ∧
        _root_.GlobalTheory.ZH.DualLattice.dotDual (M.O x)
            (Submodule.span (M.O x)
              (Set.range fun m j => g m j / θ x)) =
          Submodule.span (M.O x)
            (Set.range (θ z • (Matrix.of fun i j => g (k i) j : Matrix J J Ω)⁻¹ᵀ)) := by
    intro z x k hk hzx hxz
    have hspan := _root_.GlobalTheory.ZH.DualLattice.span_eq_span_minor (M.O x) g k
      hk.1 hk.2 (hθ x).1 (hθ z).1 hxz hzx
    refine ⟨hspan, ?_⟩
    rw [hspan]
    exact _root_.GlobalTheory.ZH.DualLattice.dotDual_span_rows _
      (_root_.GlobalTheory.ZH.DualLattice.smul_mul_smul_inv hk.1 (hθ z).1)
  let E : ∀ z : M.Z, Submodule (M.O z) (J → Ω) :=
    fun z => _root_.GlobalTheory.ZH.DualLattice.dotDual (M.O z)
      (Submodule.span (M.O z) (Set.range fun m j => g m j / θ z))
  refine ⟨⟨E, ?_⟩, ?_⟩
  · intro z
    obtain ⟨k, hk⟩ := hdiv z
    obtain ⟨W, hzW, hW⟩ := (hθ z).2
    let V : M.Z.Opens :=
      ⟨{x | M.Div
          (fun k : J → Fin n => Matrix.det (Matrix.of fun i j => g (k i) j)) k x},
        M.isOpen_setOf_div _ k⟩
    refine ⟨W ⊓ V, θ z • (Matrix.of fun i j => g (k i) j : Matrix J J Ω)⁻¹ᵀ, ⟨hzW, hk⟩, ?_,
      fun x hx => (key z x k hx.2 (hW x hx.1).1 (hW x hx.1).2).2⟩
    simp [Matrix.det_smul, Matrix.det_nonsing_inv, hk.1, (hθ z).1]
  · intro z w
    obtain ⟨k, hk⟩ := hdiv z
    have hone : θ z / θ z ∈ M.O z := by
      rw [div_self (hθ z).1]
      exact one_mem _
    obtain ⟨hN, hE⟩ := key z z k hk hone hone
    have hAB := _root_.GlobalTheory.ZH.DualLattice.smul_mul_smul_inv
      (J := J) (G := (Matrix.of fun i j => g (k i) j : Matrix J J Ω)) hk.1 (hθ z).1
    have hBA := congrArg Matrix.transpose hAB
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at hBA
    show _ ↔ ∀ v ∈ _root_.GlobalTheory.ZH.DualLattice.dotDual _ _, _
    rw [hE, hN, ← _root_.GlobalTheory.ZH.DualLattice.dotDual_span_rows _ hBA,
      mem_dotDual_iff']
    constructor
    · intro h v hv
      rw [dotProduct_comm]
      exact h v hv
    · intro h v hv
      rw [dotProduct_comm]
      exact h v hv
end _root_.GlobalTheory.ZH.DualLattice
end GlobalTheory.ZH.DualLattice
