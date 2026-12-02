-- Prove2me | solution 1 for Formalism.L2.Col.length_quot_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:49.865922+00:00
-- url     : https://prove2.me/submissions/2e67199d-dc62-400a-8e02-2a3eb4dc1d97

import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_61.Def_Formalism_SizeWindowBrackets_JointCSlopeExists
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Theorems.hex_07.hex_45.Thm_Formalism_L2_Col_exists_emultiplicity_eq_vAdd
import Theorems.hex_36.hex_be.Thm_Formalism_L2_Col_repr_coe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_14.hex_f2.Thm_Formalism_HermitianLattices_RamifiedLatticeOperators_IndexDeterminantCharacterSums_index_det
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
open Formalism.BasicNotions (vAdd)
variable {V : Type} [AddCommGroup V] [Module K V]
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule (Ow w) V) (b : Module.Basis ι (Ow w) S) (bK : Module.Basis ι K V)
    (hb : ∀ i, bK i = (b i : V)) (f : V →ₗ[K] V) (hf : S.map (f.restrictScalars (Ow w)) ≤ S)
    (hdet : LinearMap.det f ≠ 0) :
    ∃ n : ℕ, Module.length (Ow w) (S ⧸ (S.map (f.restrictScalars (Ow w))).comap S.subtype) = n ∧
      vAdd w (LinearMap.det f) = n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Ow w)
  let fS : S →ₗ[Ow w] S := (f.restrictScalars (Ow w)).restrict (fun x hx => hf ⟨x, hx, rfl⟩)
  let u : Matrix ι ι (Ow w) := LinearMap.toMatrix b b fS
  have hu : (algebraMap (Ow w) K).mapMatrix u = LinearMap.toMatrix bK bK f := by
    ext i j
    have h1 : u i j = b.repr (fS (b j)) i := LinearMap.toMatrix_apply b b fS i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h1, LinearMap.toMatrix_apply, hb,
      ← repr_coe w S b bK hb]
    rfl
  have hdu : algebraMap (Ow w) K u.det = LinearMap.det f := by
    rw [RingHom.map_det, hu, LinearMap.det_toMatrix]
  have hu0 : u.det ≠ 0 := fun h => hdet (by rw [← hdu, h, map_zero])
  obtain ⟨n, hn1, hn2⟩ := exists_emultiplicity_eq_vAdd w hϖ hu0
  refine ⟨n, ?_, by rw [← hdu]; exact hn2⟩
  rw [← hn1, ← Formalism.HermitianLattices.RamifiedLatticeOperators.IndexDeterminantCharacterSums.index_det ϖ hϖ u hu0]
  refine LinearEquiv.length_eq (Submodule.Quotient.equiv _ _ b.equivFun ?_)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hx
    refine ⟨b.equivFun ⟨z, hz⟩, ?_⟩
    have h1 : fS ⟨z, hz⟩ = x := Subtype.ext hzx
    have h2 := LinearMap.toMatrix_mulVec_repr b b fS ⟨z, hz⟩
    rw [h1] at h2
    exact h2
  · rintro ⟨z, rfl⟩
    refine ⟨fS (b.equivFun.symm z), ⟨_, (b.equivFun.symm z).2, rfl⟩, ?_⟩
    have h2 := LinearMap.toMatrix_mulVec_repr b b fS (b.equivFun.symm z)
    have h3 : (⇑(b.repr (b.equivFun.symm z)) : ι → Ow w) = z := b.equivFun.apply_symm_apply z
    rw [h3] at h2
    exact h2.symm
end Formalism.L2.Col
