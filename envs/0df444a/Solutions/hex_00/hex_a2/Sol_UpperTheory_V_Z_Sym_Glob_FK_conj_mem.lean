-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:31:12.208021+00:00
-- url     : https://prove2.me/submissions/2228302c-f57f-4796-b5e4-e8a962411415

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_cc.hex_c5.Thm_UpperTheory_V_Z_Sym_Glob_FK_Shape_eq
import Theorems.hex_86.hex_af.Thm_UpperTheory_V_Z_Sym_Glob_FK_mem_KD
import Theorems.hex_6c.hex_81.Thm_UpperTheory_V_Z_Sym_Glob_FK_mt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
variable (O : Type) [CommRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution {u : DX Δ} (hu : u ∈ ZD Δ ⊔ KD Δ O) {r : Matrix (Fin 2) (Fin 2) (Lsq K Δ)} (hr : r ∈ RL Δ O) :
    mt u * r * mt u⁻¹ ∈ RL Δ O := by
  have mt1 : mt (1 : DX Δ) = 1 := rfl
  have base : ∀ w : DX Δ, w ∈ ZD Δ ∨ w ∈ KD Δ O → ∀ s ∈ RL Δ O, mt w * s * mt w⁻¹ ∈ RL Δ O := by
    rintro w (hw | hw) s hs
    · rw [ZD, Subgroup.mem_subgroupOf, MonoidHom.mem_range] at hw
      obtain ⟨t, ht⟩ := hw
      have hc : Commute (mt w) s := by
        show Commute ((w : GL (Fin 2) (Lsq K Δ)) : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) s
        rw [← ht]
        exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) s
      rw [hc.eq, mul_assoc, ← mt_mul, mul_inv_cancel, mt1, mul_one]
      exact hs
    · obtain ⟨h1, h2⟩ := (mem_KD O w).1 hw
      exact (RL Δ O).mul_mem ((RL Δ O).mul_mem h1 hs) h2
  rw [Subgroup.sup_eq_closure] at hu
  refine (Subgroup.closure_induction
    (p := fun v _ => (∀ s ∈ RL Δ O, mt v * s * mt v⁻¹ ∈ RL Δ O) ∧ (∀ s ∈ RL Δ O, mt v⁻¹ * s * mt v ∈ RL Δ O))
    ?_ ?_ ?_ ?_ hu).1 r hr
  · intro x hx
    refine ⟨base x hx, fun s hs => ?_⟩
    have hx' : x⁻¹ ∈ ZD Δ ∨ x⁻¹ ∈ KD Δ O := hx.imp (fun h => inv_mem h) (fun h => inv_mem h)
    simpa using base x⁻¹ hx' s hs
  · refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;> simpa [mt1] using hs
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have e : mt (x * y) * s * mt (x * y)⁻¹ = mt x * (mt y * s * mt y⁻¹) * mt x⁻¹ := by
        simp only [_root_.mul_inv_rev, mt_mul, mul_assoc]
      rw [e]; exact hx1 _ (hy1 s hs)
    · have e : mt (x * y)⁻¹ * s * mt (x * y) = mt y⁻¹ * (mt x⁻¹ * s * mt x) * mt y := by
        simp only [_root_.mul_inv_rev, mt_mul, mul_assoc]
      rw [e]; exact hy2 _ (hx2 s hs)
  · rintro x - ⟨hx1, hx2⟩
    exact ⟨hx2, by simpa using hx1⟩
end UpperTheory.V.Z.Sym.Glob.FK
