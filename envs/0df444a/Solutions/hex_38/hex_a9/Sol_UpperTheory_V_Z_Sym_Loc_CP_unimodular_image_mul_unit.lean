-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.unimodular_image_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:52.786343+00:00
-- url     : https://prove2.me/submissions/4bd1e14a-79a3-426d-afb7-c8ddf14e6698

import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Theorems.hex_4a.hex_80.Thm_UpperTheory_V_Z_Sym_Loc_CP_psi_quo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
  {c t s : K} {ε : Oˣ} {β : Etau K τ}
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (z : (Etau K τ)ˣ) (Λ : Set (Etau K τ)) :
    S0 s β (((z : Etau K τ) * ·) '' Λ) = (fun v => (v.1, quo z * v.2)) '' S0 s β Λ := by
  have hq : quo z * quo z⁻¹ = 1 := by
    simp only [quo, inv_inv]
    calc (z : Etau K τ) * star ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * (((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * star (z : Etau K τ))
        = ((z : Etau K τ) * ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ))
          * star ((z : Etau K τ) * ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ)) := by
          rw [star_mul']
          ring
      _ = 1 := by simp
  have hw2 : ∀ w : K × Etau K τ, w = ((w.1, quo z⁻¹ * w.2).1, quo z * (w.1, quo z⁻¹ * w.2).2) := by
    intro w
    refine Prod.ext rfl ?_
    show w.2 = quo z * (quo z⁻¹ * w.2)
    rw [← mul_assoc, hq, one_mul]
  ext w
  constructor
  · intro hw
    refine ⟨(w.1, quo z⁻¹ * w.2), ?_, (hw2 w).symm⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hw ((z : Etau K τ) * y) ⟨y, hy, rfl⟩
    rw [hw2 w, psi_quo] at hxy
    have := (Units.mul_right_inj z).mp hxy
    rw [← this]
    exact hx
  · rintro ⟨v, hv, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [psi_quo]
    exact ⟨_, hv y hy, rfl⟩
end UpperTheory.V.Z.Sym.Loc.CP
