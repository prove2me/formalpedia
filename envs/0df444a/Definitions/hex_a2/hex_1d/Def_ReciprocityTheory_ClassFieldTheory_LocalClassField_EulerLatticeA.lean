-- Prove2me | Definitions.hex_a2.hex_1d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerLatticeA
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerLatticeA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:28.084472+00:00
-- url     : https://prove2.me/theorems/a21d7fe0-7775-5f08-8e91-5ad97f4c43e9
-- title:
--   Euler Lattice A
-- statement:
--   Definitions and structural lemmas for Euler Lattice A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/EulerLatticeA.lean

import Definitions.hex_16.hex_14.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.Euler
open _root_.Neutral.B1 Function
noncomputable section
section aux
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
def OLaddEquiv : OLadd p K ≃+ OK p K where
  toFun x := ⟨⟨x.1, x.2.1⟩, (mem_OK_iff p K _).2 x.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, (mem_OK_iff p K _).1 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
theorem map_range_OLaddEquiv (z : ℤ) :
    (zmultiplesHom (OLadd p K →+ OLadd p K) (AddMonoidHom.id _) z).range.map (OLaddEquiv p K : OLadd p K →+ OK p K) =
      (Ideal.span {(z : OK p K)}).toAddSubgroup := by
  ext y
  rw [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨OLaddEquiv p K x, ?_⟩
    have : (zmultiplesHom (OLadd p K →+ OLadd p K) (AddMonoidHom.id _) z) x = z • x := rfl
    rw [this]
    show _ = OLaddEquiv p K (z • x)
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨(OLaddEquiv p K).symm a, rfl⟩, ?_⟩
    have : (zmultiplesHom (OLadd p K →+ OLadd p K) (AddMonoidHom.id _) z) ((OLaddEquiv p K).symm a) =
      z • (OLaddEquiv p K).symm a := rfl
    rw [this]
    show OLaddEquiv p K (z • (OLaddEquiv p K).symm a) = _
    rw [map_zsmul, zsmul_eq_mul, mul_comm, AddEquiv.apply_symm_apply]
def quotOLaddEquiv (z : ℤ) :
    (OLadd p K ⧸ (zmultiplesHom (OLadd p K →+ OLadd p K) (AddMonoidHom.id _) z).range) ≃
      (OK p K ⧸ Ideal.span {(z : OK p K)}) :=
  (QuotientAddGroup.congr _ _ (OLaddEquiv p K) (map_range_OLaddEquiv p K z)).toEquiv
attribute [local instance] zpAlgOK
end aux
attribute [local instance] zpAlgOK
variable (p : ℕ) [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
end
end ReciprocityTheory.DiscreteGroups.LocalClassField.Euler


