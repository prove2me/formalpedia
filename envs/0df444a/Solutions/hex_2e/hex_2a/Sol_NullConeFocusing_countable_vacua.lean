-- Prove2me | solution 1 for NullConeFocusing.countable_vacua
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:24:17.918732+00:00
-- url     : https://prove2.me/submissions/72ac16b0-6412-460a-96c2-f758cddf4d8f

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped Topology



namespace NullConeFocusing
open Filter
open scoped Topology
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem infinite_sectors {J : Type*} [Infinite J] (v : J → H)
    (independent : LinearIndependent ℂ v) (L : H →ₗ[ℂ] V) :
    ∃ (F : Finset J) (z : J → ℂ), (∑ j ∈ F, z j • v j) ≠ 0 ∧
      L (∑ j ∈ F, z j • v j) = 0 := by
  have dep : ¬LinearIndependent ℂ (fun j => L (v j)) :=
    Module.Finite.not_linearIndependent_of_infinite _
  obtain ⟨F, z, hz, j, hj, hn⟩ := not_linearIndependent_iff.mp dep
  exact ⟨F, z, fun h => hn (linearIndependent_iff'.mp independent F z h j hj), by simpa using hz⟩

/-- One fixed model with countably many orthogonal boundary vacua. All
witnesses have finite sector support, even for arbitrary joint readings. -/
def boundaryVacua : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩

theorem checked_countable_vacua (L : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] V) :
    ∃ (F : Finset ℕ) (z : ℕ → ℂ), (∑ j ∈ F, z j • boundaryVacua j) ≠ 0 ∧
      L (∑ j ∈ F, z j • boundaryVacua j) = 0 :=
  infinite_sectors boundaryVacua boundaryVacua.orthonormal.linearIndependent L

end
end NullConeFocusing


theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]  (L : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] V) :
    let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
      ⟨LinearIsometryEquiv.refl ℂ _⟩
    ∃ (F : Finset ℕ) (z : ℕ → ℂ), (∑ j ∈ F, z j • (b j)) ≠ 0 ∧
      L (∑ j ∈ F, z j • (b j)) = 0 := by
  exact NullConeFocusing.checked_countable_vacua L
