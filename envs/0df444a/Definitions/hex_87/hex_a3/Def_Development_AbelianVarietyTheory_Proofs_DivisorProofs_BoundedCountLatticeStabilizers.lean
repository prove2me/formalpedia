-- Prove2me | Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:31:26.951528+00:00
-- url     : https://prove2.me/theorems/87a3807b-d758-538a-8e67-f6271579379b
-- title:
--   Bounded Count Lattice Stabilizers
-- statement:
--   Definitions and structural lemmas for Bounded Count Lattice Stabilizers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
namespace GlobalTheory.StabClassCount
section Abstract
variable {ι A G : Type} [AddCommGroup A] [Group G] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  (Λ : ∀ i, AddSubgroup (V i)) (φ : ∀ i, A →+ V i) (ρ : ∀ i, G →* AddMonoid.End (V i)) (m : ℕ)
def sub (g : G) : AddSubgroup A := ⨅ i, ((Λ i).map (m • (ρ i g : V i →+ V i))).comap (φ i)
variable {Λ φ ρ m}
end Abstract
def colAct (n : ℕ) (R : Type) [CommRing R] : GL (Fin n) R →* AddMonoid.End (Fin n → R) where
  toFun g := (Matrix.mulVecLin g.1).toAddMonoidHom
  map_one' := AddMonoidHom.ext fun y => Matrix.one_mulVec y
  map_mul' g h := AddMonoidHom.ext fun y => (Matrix.mulVec_mulVec y g.1 h.1).symm
end GlobalTheory.StabClassCount


