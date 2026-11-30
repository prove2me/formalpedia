-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.fv_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:36:24.485463+00:00
-- url     : https://prove2.me/submissions/c1b610ae-53fe-49b1-bf42-7aa4f7dea71f

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_39.hex_9d.Thm_UpperTheory_V_Z_Sym_Loc_PS_even_or
import Theorems.hex_f2.hex_a2.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_key
import Theorems.hex_50.hex_53.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_injOn
import Theorems.hex_86.hex_18.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_sub
import Theorems.hex_36.hex_cd.Thm_UpperTheory_V_Z_Sym_Loc_PS_gs_fin
import Theorems.hex_55.hex_6c.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_sc
import Theorems.hex_7c.hex_63.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_ml
import Theorems.hex_b7.hex_ea.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_unit
import Theorems.hex_ac.hex_29.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_ml
import Theorems.hex_b6.hex_19.Thm_UpperTheory_V_Z_Sym_Loc_PS_nU_sc
import Theorems.hex_88.hex_60.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_mem
import Theorems.hex_f5.hex_7b.Thm_UpperTheory_isLattice_iff_fixedPoint_quadraticTorus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) (t p : Kˣ) (hp : ¬ EvenVal O (p : K)) :
    (Fv O τ).ncard = (Gs O τ t 1).ncard + (Gs O τ (t * p : Kˣ) 1).ncard := by
  have aux : ∀ (t : Kˣ) (t' : K) (S : Set (Etau K τ)), IsFixP O τ t' S → (∃ c ∈ Cint O τ, Gen O τ S c) →
      EvenVal O (t' / t) → cls τ S ∈ cls τ '' Gs O τ t 1 := by
    rintro t t' S h ⟨c, hc, hg⟩ ⟨ε, s, hs, e⟩
    refine ⟨ml (sc τ (Units.mk0 s hs)) S, ⟨fix_ml _ ?_, _, mul_mem (sc_mem _) hc, by rw [one_mul]; exact gen_ml hg _⟩,
      cls_sc _ _⟩
    convert fix_unit ε⁻¹ h using 1
    rw [div_eq_iff t.ne_zero] at e
    rw [e, nU_sc, Units.val_pow_eq_pow_val, Units.val_mk0, mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one]
    ring
  have hU : Fv O τ = cls τ '' Gs O τ t 1 ∪ cls τ '' Gs O τ (t * p : Kˣ) 1 := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (cls_sub L hτ _) (cls_sub L hτ _))
    rintro _ ⟨S, hl, hs, hg, rfl⟩
    obtain ⟨t', h0, h⟩ := (UpperTheory.isLattice_iff_fixedPoint_quadraticTorus O K Δ τ L hτ S).2 hl hs
    rcases even_or L (div_ne_zero h0 t.ne_zero) p.ne_zero hp with e | e
    · exact Or.inl (aux _ _ _ h hg e)
    · exact Or.inr (aux _ _ _ h hg (by rwa [div_div, ← Units.val_mul] at e))
  rw [hU, Set.ncard_union_eq ?_ ((gs_fin L hτ _ _).image _) ((gs_fin L hτ _ _).image _),
    (cls_injOn L _).ncard_image, (cls_injOn L _).ncard_image]
  rw [Set.disjoint_left]
  rintro _ ⟨S, h, rfl⟩ ⟨S', h', e⟩
  obtain ⟨s, ε, -, hε⟩ := cls_key L h h' e.symm
  exact hp ⟨ε, s, s.ne_zero, mul_right_cancel₀ t.ne_zero (by rw [← hε, Units.val_mul, mul_comm])⟩
end UpperTheory.V.Z.Sym.Loc.PS
