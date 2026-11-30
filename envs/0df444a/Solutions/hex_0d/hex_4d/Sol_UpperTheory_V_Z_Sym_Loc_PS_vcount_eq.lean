-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.vcount_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:33:40.330641+00:00
-- url     : https://prove2.me/submissions/d338adff-edb6-49b0-b911-6d52c6cdd03d

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_c0.hex_2f.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_eq
import Theorems.hex_15.hex_86.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_ml
import Theorems.hex_e5.hex_70.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_ex
import Theorems.hex_ac.hex_29.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_ml
import Theorems.hex_19.hex_37.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_uniq
import Theorems.hex_57.hex_07.Thm_UpperTheory_V_Z_Sym_Loc_PS_lat_ml
import Theorems.hex_88.hex_60.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_mem
import Theorems.hex_4d.hex_73.Thm_UpperTheory_V_Z_Sym_Loc_PS_stab_ml
import Theorems.hex_2c.hex_b3.Thm_UpperTheory_V_Z_Sym_Loc_wCard
import Theorems.hex_69.hex_e2.Thm_UpperTheory_quadraticTorus_fixedVertices_finite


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
theorem _root_.solution (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) : vcount O τ ω = ((Fv O τ).ncard : ℂ) := by
  letI := mulAct τ
  let P : Set (Set (Set (Etau K τ))) := {X | ∃ S, IsLat O τ S ∧ (∀ y ∈ S, ω * y ∈ S) ∧ X = cls τ S}
  have hs : ∀ (z : (Etau K τ)ˣ) (S : Set (Etau K τ)), z • cls τ S = cls τ (ml z S) := fun z S => cls_ml z S
  rw [← wCard _ _ (Cint O τ) P (Fv O τ) ?_ ?_ (UpperTheory.quadraticTorus_fixedVertices_finite O K Δ τ L hτ) ?_ ?_ ?_]
  · unfold vcount
    congr 1
  · rintro z _ ⟨S, hl, hst, rfl⟩
    exact ⟨_, lat_ml hl z, stab_ml hst z, hs z S⟩
  · rintro _ ⟨S, hl, hst, -, rfl⟩
    exact ⟨S, hl, hst, rfl⟩
  · rintro z hz _ ⟨S, hl, hst, ⟨c, hc, hg⟩, rfl⟩
    exact ⟨_, lat_ml hl z, stab_ml hst z, ⟨_, mul_mem hz hc, gen_ml hg z⟩, hs z S⟩
  · rintro _ ⟨S, hl, hst, rfl⟩
    obtain ⟨y, hy⟩ := gen_ex L hτ hl
    exact ⟨y⁻¹, _, lat_ml hl _, stab_ml hst _, ⟨_, by simp, gen_ml hy _⟩, hs _ S⟩
  · rintro z _ ⟨S, -, -, ⟨c, hc, hg⟩, rfl⟩ ⟨S', -, -, ⟨c', hc', hg'⟩, e⟩
    refine ⟨z, ?_, rfl⟩
    rw [hs] at e
    obtain ⟨s, e⟩ := cls_eq e
    have h1 := gen_ml hg' (sc τ s)
    rw [← e] at h1
    have := mul_mem (mul_mem (mul_mem (sc_mem s) hc') (gen_uniq h1 (gen_ml hg z))) (inv_mem hc)
    rwa [mul_inv_cancel_left, mul_inv_cancel_right] at this
end UpperTheory.V.Z.Sym.Loc.PS
