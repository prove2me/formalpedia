-- Prove2me | Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:21.561776+00:00
-- url     : https://prove2.me/theorems/2a6ed57f-70b1-5173-adee-e9993c01e198
-- title:
--   Unit At Of Mul Right
-- statement:
--   Definitions and structural lemmas for Unit At Of Mul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitAtOfMulRight.lean

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
section Alg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
abbrev chartQ {κ : Type} (x : κ → Ω) (c : κ) : Subalgebra ℚ Ω :=
  Algebra.adjoin ℚ (Set.range fun j => x j / x c)
abbrev invAdj (A : Subalgebra ℚ Ω) (h : Ω) : Subalgebra ℚ Ω :=
  Algebra.adjoin ℚ (insert h⁻¹ (A : Set Ω))
theorem le_invAdj (A : Subalgebra ℚ Ω) (h : Ω) : A ≤ invAdj A h := fun _ ha =>
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
abbrev primeUnder (A : Subalgebra ℚ Ω) (g : Ω) (q : Ideal (invAdj A g)) : Ideal A :=
  q.comap (Subalgebra.inclusion (le_invAdj A g)).toRingHom
end Alg
section Pts
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
variable [CharZero Ω]
end Pts
section Gens
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {N : ℕ}
abbrev ratEval (x : Fin (N + 1) → Ω) (c : Fin (N + 1)) (G : MRing (fun _ : Unit => Fin (N + 1))) : Ω :=
  MvPolynomial.aeval (fun p : (Σ _ : Unit, Fin (N + 1)) => x p.2 / x c) G
def bdGens (ξ : Spec (CommRingCat.of Ω) ⟶ X) (x : Fin (N + 1) → Ω) (B : Set (Cpt ξ)) :
    Set (MRing (fun _ : Unit => Fin (N + 1))) :=
  {G | ∃ d : ℕ, G.IsHomogeneous d ∧ ∀ c', ∀ q ∈ B, InChart ξ x c' q → ¬ unitAt ξ q (ratEval x c' G)}
end Gens
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl


