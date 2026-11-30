-- Prove2me | Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_RepIndep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_RepIndep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:09:03.477601+00:00
-- url     : https://prove2.me/theorems/3a172ca8-5fda-53d4-bab8-485e42b644d9
-- title:
--   Rep Indep
-- statement:
--   Definitions and structural lemmas for Rep Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceFibreCardinality/RepIndep.lean

import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Tf
section
variable {Γ G V : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] {B : Base Γ G V} {s : B.Tw} {f : G → ℂ}
theorem rep_indep (hf : s.IsTest f) (φ : B.Forms) (h y : G) :
    f (s.θ (y : G ⧸ B.U).out) • s.Θ (φ.1 (h * (y : G ⧸ B.U).out)) = f (s.θ y) • s.Θ (φ.1 (h * y)) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul B.U y
  rw [hu, map_mul, hf.right, ← mul_assoc, φ.2.2, map_smul, smul_smul, mul_right_comm,
    Units.inv_mul, one_mul]
theorem fin_supp (hf : s.IsTest f) (k : G ⧸ B.U → V) :
    (Function.support fun x : G ⧸ B.U => f (s.θ x.out) • k x).Finite := by
  refine hf.fin.subset fun x hx => ?_
  rw [Function.mem_support] at hx
  rw [Set.mem_setOf_eq]
  intro h0
  exact hx (by rw [h0, zero_smul])
theorem opF_mem (hf : s.IsTest f) (φ : B.Forms) : s.opF f φ.1 ∈ B.Forms := by
  refine ⟨fun γ g => ?_, fun g u => ?_⟩
  · unfold Base.Tw.opF
    have hθ : s.θ.symm (B.ι γ) = B.ι (s.θΓ.symm γ) := by
      rw [MulEquiv.symm_apply_eq, s.comm, MulEquiv.apply_symm_apply]
    have key : B.W γ (∑ᶠ x : G ⧸ B.U, f (s.θ x.out) • s.Θ (φ.1 (s.θ.symm g * x.out)))
        = ∑ᶠ x : G ⧸ B.U, B.W γ (f (s.θ x.out) • s.Θ (φ.1 (s.θ.symm g * x.out))) :=
      (B.W γ).toAddMonoidHom.map_finsum (fin_supp hf _)
    rw [key]
    refine finsum_congr fun x => ?_
    rw [map_smul, map_mul, hθ, mul_assoc, φ.2.1, s.int, MulEquiv.apply_symm_apply]
  · unfold Base.Tw.opF
    rw [smul_finsum' _ (fin_supp hf _)]
    let e : Equiv.Perm (G ⧸ B.U) := MulAction.toPerm ((s.θ.symm (u : G))⁻¹)
    rw [← finsum_comp_equiv e]
    refine finsum_congr fun x => ?_
    have hex : e x = (((s.θ.symm (u : G))⁻¹ * x.out : G) : G ⧸ B.U) := by
      show (s.θ.symm (u : G))⁻¹ • x = _
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [hex, rep_indep hf φ (s.θ.symm (g * u)) ((s.θ.symm (u : G))⁻¹ * x.out)]
    have hg : s.θ.symm (g * ↑u) * ((s.θ.symm (u : G))⁻¹ * x.out) = s.θ.symm g * x.out := by
      rw [map_mul, mul_assoc, mul_inv_cancel_left]
    have hf1 : f (s.θ ((s.θ.symm (u : G))⁻¹ * x.out)) = (B.ω u : ℂ) * f (s.θ x.out) := by
      rw [map_mul, map_inv, MulEquiv.apply_symm_apply]
      have hl := hf.left u⁻¹ (s.θ x.out)
      simp only [Subgroup.coe_inv, InvMemClass.coe_inv] at hl
      rw [hl, map_inv, inv_inv]
    rw [hg, hf1, mul_smul]
def opL (hf : s.IsTest f) : Module.End ℂ B.Forms where
  toFun φ := ⟨s.opF f φ.1, opF_mem hf φ⟩
  map_add' φ ψ := by
    refine Subtype.ext (funext fun g => ?_)
    change s.opF f (φ.1 + ψ.1) g = s.opF f φ.1 g + s.opF f ψ.1 g
    unfold Base.Tw.opF
    rw [← finsum_add_distrib (fin_supp hf _) (fin_supp hf _)]
    refine finsum_congr fun x => ?_
    rw [Pi.add_apply, map_add, smul_add]
  map_smul' c φ := by
    refine Subtype.ext (funext fun g => ?_)
    change s.opF f (c • φ.1) g = c • s.opF f φ.1 g
    unfold Base.Tw.opF
    rw [smul_finsum' _ (fin_supp hf _)]
    refine finsum_congr fun x => ?_
    rw [Pi.smul_apply, map_smul, smul_comm]
end
end UpperTheory.V.Z.Sym.Tf


