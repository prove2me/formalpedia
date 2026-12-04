-- Prove2me | Definitions.hex_32.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_Final
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_Final
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:47:24.711775+00:00
-- url     : https://prove2.me/theorems/32065b54-ce19-5cc8-a9c3-12a2c81b0dcb
-- title:
--   Final
-- statement:
--   Definitions and structural lemmas for Final, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/Final.lean

import Definitions.hex_55.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AbsInvOf
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison TensorProduct
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
def CIn (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (r : Res l K) (f : ℕ) : Prop :=
  ∃ (Amp : ∀ M : Model l K, E.LineData M.X → Prop) (N : ℕ) (F : Pb.Fac r N), (per l K).Facts ∧ EtSide (l := l) (K := K) Model.Sm ∧
    (dat Amp).Laws Model.Sm ∧ Nonempty (BMap Model.Sm (dat Amp)) ∧ Nonempty (PMap Model.Sm (dat Amp)) ∧ f ∣ N ∧ Pb.Mid.TeichmullerCongruence r N ∧
    ∀ M : Model l K, M.Sm → ∀ j, Pin F M j ∧ BIn M j
def Final : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
  [IsDomain (OK l K)] [IsDiscreteValuationRing (OK l K)] (r : Res l K) (f : ℕ), 0 < f → (∀ x : r.k, x ^ l ^ f = x) → CIn l K r f →
  ∀ (ϖ : OK l K), Irreducible ϖ → ∀ (M : Model l K), M.Sm → ∀ (n j : ℕ) (T : Fin (n + 1) → Corr l M.X)
    (hr : ∀ i, (T i).r ≫ M.p = (T i).p ≫ M.p), PtId l (l ^ f) n (fn M.p ϖ) T →
  ∀ A : Fin (n + 1) → (M.V j →ₗ[ℚ_[l]] M.V j), (∀ i, IsHk M (T i) (hr i) j (A i)) → ∀ B₀ : PB l K, ∃ N : ℕ, ∀ x, IsInv B₀ M j x →
    ∑ i : Fin (n + 1), ((-1) ^ (i : ℕ) * ((l ^ f : ℕ) : ℤ) ^ ((i : ℕ).choose 2)) •
      TensorProduct.map (A i) (B₀.φ.toLinearMap ^ (f * (n - i + N))) x = 0
end UpperTheory.Ru.crystallineComparison


