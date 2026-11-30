-- Prove2me | solution 1 for P2M_UpperTheory_V_Z_Sym_Glob_finG_stab__cd875a2f30cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:34:01.322497+00:00
-- url     : https://prove2.me/submissions/d5989803-529a-4351-9739-4c766c14f806

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Theorems.hex_87.hex_3f.Thm_UpperTheory_V_Z_Sym_Glob_finG_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {D : Dat Δ} {V : Type} [AddCommGroup V] [Module ℂ V] {ch : F → ℂ} {B : Base (U3 Δ) (GA Δ) V} {s : B.Tw}
    (hD : D.Ok) (hB : D.IsBG ch B s) (g : GA Δ) :
    B.Γ₀.relIndex ((B.U.map (MulAut.conj g).toMonoidHom).comap B.ι) ≠ 0 := by
  haveI := hD.real
  have hfin := finG_stab hD.neg B.ι hB.ι g
  rw [hB.Γ₀, Subgroup.relIndex_bot_left]
  have hsub : (((B.U.map (MulAut.conj g).toMonoidHom).comap B.ι : Subgroup (U3 Δ)) : Set (U3 Δ)) ⊆
      {γ : U3 Δ | ∀ v, (g⁻¹ * B.ι γ * g).1 v ∈ KU (Ov v) (cv v Δ)} := by
    intro γ hγ
    simp only [Subgroup.coe_comap, Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map] at hγ
    obtain ⟨u, hu, hue⟩ := hγ
    have hu' : u ∈ D.UG := hB.U ▸ hu
    have e : g⁻¹ * B.ι γ * g = u := by
      rw [← hue]
      simp [MulAut.conj_apply, mul_assoc]
    show ∀ v, (g⁻¹ * B.ι γ * g).1 v ∈ KU (Ov v) (cv v Δ)
    rw [e]
    intro v
    simp only [Dat.UG, RPG.box, Subgroup.mem_iInf, Subgroup.mem_comap] at hu'
    have hv := hu' v
    by_cases hs : v ∈ D.Sg
    · have hJ : D.Jv v = (D.S v).J := by simp [Dat.Jv, hs]
      rw [hJ] at hv
      exact (hD.sig v hs).J_le hv
    · have hJ : D.Jv v = KU (Ov v) (cv v Δ) := by simp [Dat.Jv, hs]
      rw [hJ] at hv
      exact hv
  haveI : Finite ((B.U.map (MulAut.conj g).toMonoidHom).comap B.ι) := (hfin.subset hsub).to_subtype
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
end UpperTheory.V.Z.Sym.Glob
