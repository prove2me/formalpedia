-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.orb_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:26.846792+00:00
-- url     : https://prove2.me/submissions/fe4a74a9-5c30-4f64-ab34-cff962424158

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Definitions.hex_fa.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ScalarComm
import Theorems.hex_c4.hex_cc.Thm_UpperTheory_V_Z_Sym_Loc_wTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {T G G' : Type} [CommGroup T] [Group G] [Group G'] (ι : T →* G) (ι' : T →* G') (C : Subgroup T) (θ : G →* G) (θ' : G' →* G')
    (U : Subgroup G) (U' : Subgroup G') (f : G → ℂ) (f' : G' → ℂ) (δ : G) (δ' : G') (e : G ≃ G') (h1 : ∀ t y, e (ι t * y) = ι' t * e y)
    (h2 : ∀ y y', y⁻¹ * y' ∈ U ↔ (e y)⁻¹ * e y' ∈ U') (h3 : ∀ y, f (y⁻¹ * δ * θ y) = f' ((e y)⁻¹ * δ' * θ' (e y)))
    (h4 : ∀ y y', y⁻¹ * y' ∈ U → f (y⁻¹ * δ * θ y) = f (y'⁻¹ * δ * θ y')) (h5 : ∀ t, (ι t)⁻¹ * δ * θ (ι t) = δ) :
    orb ι C θ U f δ = orb ι' C θ' U' f' δ' := by
  classical
  letI : MulAction T (G ⧸ U) := MulAction.compHom (G ⧸ U) ι
  letI : MulAction T (G' ⧸ U') := MulAction.compHom (G' ⧸ U') ι'
  have sm : ∀ (t : T) (y : G), t • (y : G ⧸ U) = ((ι t * y : G) : G ⧸ U) := fun _ _ => rfl
  have sm' : ∀ (t : T) (y : G'), t • (y : G' ⧸ U') = ((ι' t * y : G') : G' ⧸ U') := fun _ _ => rfl
  have kmk : ∀ y : G, f ((Quotient.out (y : G ⧸ U))⁻¹ * δ * θ (Quotient.out (y : G ⧸ U))) =
      f (y⁻¹ * δ * θ y) := by
    intro y
    apply h4
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have kmk' : ∀ y : G, f' ((Quotient.out ((e y : G') : G' ⧸ U'))⁻¹ * δ' *
      θ' (Quotient.out ((e y : G') : G' ⧸ U'))) = f (y⁻¹ * δ * θ y) := by
    intro y
    have hy : (e.symm (Quotient.out ((e y : G') : G' ⧸ U')))⁻¹ * y ∈ U := by
      rw [h2, e.apply_symm_apply, ← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [← e.apply_symm_apply (Quotient.out ((e y : G') : G' ⧸ U')), ← h3, h4 _ _ hy]
  have conj : ∀ (t : T) (y : G), f ((ι t * y)⁻¹ * δ * θ (ι t * y)) = f (y⁻¹ * δ * θ y) := by
    intro t y
    rw [show (ι t * y)⁻¹ * δ * θ (ι t * y) = y⁻¹ * ((ι t)⁻¹ * δ * θ (ι t)) * θ y by
      rw [map_mul]
      group, h5]
  have hsurj : ∀ q' : G' ⧸ U', ∃ y : G, ((e y : G') : G' ⧸ U') = q' := by
    intro q'
    refine QuotientGroup.induction_on q' fun y' => ?_
    exact ⟨e.symm y', by rw [e.apply_symm_apply]⟩
  unfold orb
  refine wTrans T (G ⧸ U) (G' ⧸ U') C _ _
    (fun q q' => ∃ y : G, (y : G ⧸ U) = q ∧ ((e y : G') : G' ⧸ U') = q') ?_ ?_ ?_ ?_ ?_ ?_
  · intro t q
    refine QuotientGroup.induction_on q fun y => ?_
    rw [sm, kmk, kmk, conj]
  · intro t q'
    obtain ⟨y, rfl⟩ := hsurj q'
    rw [sm', ← h1, kmk', kmk', conj]
  · rintro t q q' ⟨y, rfl, rfl⟩
    exact ⟨ι t * y, sm t y, by rw [sm', h1]⟩
  · rintro q q' ⟨y, rfl, rfl⟩
    rw [kmk, kmk']
  · intro q _
    refine ⟨((e (Quotient.out q) : G') : G' ⧸ U'), ⟨Quotient.out q, QuotientGroup.out_eq' q, rfl⟩, ?_⟩
    rintro q'' ⟨y, hy, rfl⟩
    apply QuotientGroup.eq.mpr
    rw [← h2, ← QuotientGroup.eq, hy, QuotientGroup.out_eq']
  · intro q' _
    obtain ⟨y0, hy0⟩ := hsurj q'
    refine ⟨(y0 : G ⧸ U), ⟨y0, rfl, hy0⟩, ?_⟩
    rintro q ⟨y, rfl, hy⟩
    apply QuotientGroup.eq.mpr
    rw [h2, ← QuotientGroup.eq, hy, hy0]
end UpperTheory.V.Z.Sym.Loc
