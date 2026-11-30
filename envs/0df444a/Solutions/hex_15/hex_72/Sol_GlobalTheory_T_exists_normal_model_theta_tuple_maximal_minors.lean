-- Prove2me | solution 1 for GlobalTheory.T.exists_normal_model_theta_tuple_maximal_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:23:07.7325+00:00
-- url     : https://prove2.me/submissions/85bec0f8-332c-4906-80d2-59b2b6b1143f

import Mathlib
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalModelThetaTupleMaximalMinors
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalModelThetaTupleMaximalMinorsStatement
import Theorems.hex_78.hex_7e.Thm_GlobalTheory_ZH_exists_minor_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω), S.HasTests → Module.Finite (Subfield.closure (Set.range (algebraMap o Ω) ∪ {x | ∃ i j, x = S.th j / S.th i})) Ω → ∃ (n a : ℕ) (GG : Fin n → S.J → Ω) (X Z : RatModel o Ω) (U₀ : Z.Z.Opens) (EE : Z.Lat S.J) (f : Z.Z ⟶ X.Z) (Xab : X.Z.Opens), X.IsNm S.th ∧ IsProjOver X.s ∧ Z.IsNm (fun q : S.Gam × (S.J → Fin n) => S.th q.1 * Matrix.det (Matrix.of fun i j => GG (q.2 i) j)) ∧ S.Over₀ Z U₀ ∧ S.IsEE Z U₀ EE ∧ X.IsHom Z (AlgHom.id o Ω) f ∧ (Xab : Set X.Z) = {x | S.TT X x = ⊥} ∧ IsIso (f ∣_ Xab) ∧ (∀ z : Z.Z, ∀ x₀ ∈ S.supI Z z, ∀ w : S.J → Ω, w ∈ Submodule.span (Z.O z) (Set.range fun k j => GG k j / S.th x₀ ^ a) ↔ ∀ v ∈ EE.E z, w ⬝ᵥ v ∈ Z.O z) ∧ ∀ z : Z.Z, ∀ x₀ ∈ S.supI Z z, (∀ k : S.J → Fin n, Matrix.det (Matrix.of fun i j => GG (k i) j) / S.th x₀ ^ (a * Fintype.card S.J) ∈ Z.O z) ∧ (S.TT Z z = ⊥ ↔ ∃ k : S.J → Fin n, Matrix.det (Matrix.of fun i j => GG (k i) j) ≠ 0 ∧ S.th x₀ ^ (a * Fintype.card S.J) / Matrix.det (Matrix.of fun i j => GG (k i) j) ∈ Z.O z) := by
  first | exact @GlobalTheory.ZH.exists_minor_model | exact GlobalTheory.ZH.exists_minor_model | (intros; apply GlobalTheory.ZH.exists_minor_model <;> assumption)
end _root_.GlobalTheory.T
