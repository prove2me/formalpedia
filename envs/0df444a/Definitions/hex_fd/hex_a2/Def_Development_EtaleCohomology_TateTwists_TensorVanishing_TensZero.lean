-- Prove2me | Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
-- name    : Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:02.305596+00:00
-- url     : https://prove2.me/theorems/fda2a2be-4395-5c24-8cf6-40e41b24d063
-- title:
--   Tens Zero
-- statement:
--   Definitions and structural lemmas for Tens Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
namespace LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R]
abbrev Ix (w : ℤ) := {p : ℤ × ℤ // p.1 + p.2 = w}
variable {C J T : Cx R}
abbrev Cmp (C J : Cx R) (U : Scheme.{0}) (w : ℤ) : Ix w → Type 1 :=
  fun q => Sec (C.X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U
def Dm (U : Scheme.{0}) (w w' : ℤ) (hw : w + 1 = w') : Tens C J U w →ₗ[ULift.{1} R] Tens C J U w' := by
  classical
  exact DirectSum.toModule _ _ _ fun p =>
    DirectSum.lof (ULift.{1} R) (Ix w') (Cmp C J U w') ⟨(p.1.1 + 1, p.1.2), by have := p.2; simp only at this ⊢; omega⟩ ∘ₗ
      TensorProduct.map ((C.d p.1.1 (p.1.1 + 1)).hom.app (op U)).hom LinearMap.id +
    ((p.1.1.negOnePow : ℤ)) • (DirectSum.lof (ULift.{1} R) (Ix w') (Cmp C J U w')
      ⟨(p.1.1, p.1.2 + 1), by have := p.2; simp only at this ⊢; omega⟩ ∘ₗ
      TensorProduct.map LinearMap.id ((J.d p.1.2 (p.1.2 + 1)).hom.app (op U)).hom)
end LateralTheory.EtaleFoundations.stairPf


