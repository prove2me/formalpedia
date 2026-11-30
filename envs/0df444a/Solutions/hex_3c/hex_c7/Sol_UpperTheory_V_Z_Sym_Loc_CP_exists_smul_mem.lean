-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:27:28.854137+00:00
-- url     : https://prove2.me/submissions/e673d4d9-667b-4a93-8237-9420f153a579

import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open IsLocalRing
variable {O K V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {B : V →ₗ[K] V →ₗ[K] K} {S : Submodule O V}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (hf : S.FG) (hd : ∀ y, y ∈ S ↔ ∀ x ∈ S, B x y ∈ (algebraMap O K).range) (y : V) :
    ∃ k : K, k ≠ 0 ∧ k • y ∈ S := by
  haveI := L.frac
  classical
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) (s.image fun x => B x y)
  refine ⟨algebraMap O K b, (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 (nonZeroDivisors.ne_zero b.2), (hd _).2 fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha⟩ := hb _ (Finset.mem_image_of_mem _ hx)
    exact ⟨a, by rw [ha, map_smul, Algebra.smul_def, smul_eq_mul]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, LinearMap.map_smul₂, smul_eq_mul]
    exact mul_mem ⟨a, rfl⟩ hx
end UpperTheory.V.Z.Sym.Loc.CP
