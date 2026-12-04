-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.cellFun_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:35:24.821667+00:00
-- url     : https://prove2.me/submissions/d1fcb30f-aa10-41e2-831e-46ac31db099c

import Mathlib
import Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
import Definitions.hex_66.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedLift
import Theorems.hex_a1.hex_11.Thm_DiscreteGroups_sglob_DzRed_rep_mul_apply
import Theorems.hex_2f.hex_2e.Thm_DiscreteGroups_sglob_DzRed_exists_lift_unipB
import Theorems.hex_b8.hex_b0.Thm_DiscreteGroups_sglob_DzRed_cellFun_eq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
include hi
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution (hψ : ∀ x : ℤ_[g], ψ (i (x : ℚ_[g])) = ψ₀ (PadicInt.toZMod x)) {m : ℕ} {V' : Type}
    [AddCommGroup V'] [Module ℂ V']
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (l' : Module.Dual ℂ V') (v' : V')
    (hl' : IsFunctional ψ⁻¹ ρ₀ l')
    (hv' : ∀ x : GL (Fin m) ℤ_[g], (∀ a b : Fin m, a < b → (red g m x : Mt g m) a b = 0) →
      ρ₀ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g m x)) v' = v')
    (s : Gn g m → GL (Fin m) ℤ_[g]) (hs : ∀ κ, red g m (s κ) = κ) {u : Gn g m} (hu : u ∈ unipB (ZMod g) (Fin m))
    (x : Gn g m) :
    cellFun i ρ₀ l' v' s (u * x) = (((ψ₀ (superDiag u))⁻¹ : Circle) : ℂ) * cellFun i ρ₀ l' v' s x := by
  obtain ⟨κ, hred, hmem, hsd⟩ := exists_lift_unipB i hi hψ hu
  rw [show u * x = red g m (κ * s x) by rw [map_mul, hred, hs], cellFun_eq i ρ₀ l' v' hv' s hs,
    map_mul (inc g m), map_mul (Matrix.GeneralLinearGroup.map i.toRingHom), rep_mul_apply, hl' _ hmem, AddChar.inv_apply', hsd]
  rfl
end DiscreteGroups.sglob.DzRed
