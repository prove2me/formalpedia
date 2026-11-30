-- Prove2me | Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:06:35.643675+00:00
-- url     : https://prove2.me/theorems/3ccc7ac1-856b-5158-aa40-3af00149f97d
-- title:
--   Archimedean
-- statement:
--   Definitions and structural lemmas for Archimedean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Archimedean.lean

import Mathlib
import Definitions.hex_8f.hex_44.Def_GroundTheory_AutomorphicForms_GKModules_GKModule
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_homeomorphMixedSpace_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
def ArchMatrix : Type _ := Matrix (Fin n) (Fin n) (mixedSpace K)
open scoped Classical in
instance : NormedRing (ArchMatrix K n) := Matrix.linftyOpNormedRing
open scoped Classical in
instance : NormedAlgebra ℝ (ArchMatrix K n) := Matrix.linftyOpNormedAlgebra
instance : FiniteDimensional ℝ (ArchMatrix K n) := by
  change FiniteDimensional ℝ (Matrix (Fin n) (Fin n) (mixedSpace K)); infer_instance
instance : CompleteSpace (ArchMatrix K n) := FiniteDimensional.complete ℝ _
abbrev archGroup : Subgroup (ArchMatrix K n)ˣ := ⊤
abbrev archLie : Submodule ℝ (ArchMatrix K n) := ⊤
instance : NormedAddCommGroup (archLie K n) := Submodule.normedAddCommGroup _
instance : NormedSpace ℝ (archLie K n) := Submodule.normedSpace _
def archMatrixEquiv : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K) ≃+* ArchMatrix K n :=
  RingEquiv.mapMatrix (m := Fin n) (InfiniteAdeleRing.ringEquiv_mixedSpace K)
theorem continuous_archMatrixEquiv : Continuous (archMatrixEquiv K n) := by
  change Continuous fun M : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K) =>
    M.map (GroundTheory.Global.homeomorphMixedSpace K)
  exact continuous_id.matrix_map (GroundTheory.Global.homeomorphMixedSpace K).continuous
theorem continuous_archMatrixEquiv_symm : Continuous (archMatrixEquiv K n).symm := by
  have he : ⇑(GroundTheory.Global.homeomorphMixedSpace K).symm =
      ⇑(InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
    funext x
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
    rw [RingEquiv.apply_symm_apply, ← GroundTheory.Global.homeomorphMixedSpace_apply,
      Homeomorph.apply_symm_apply]
  change Continuous fun M : Matrix (Fin n) (Fin n) (mixedSpace K) =>
    M.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  rw [← he]
  exact continuous_id.matrix_map (GroundTheory.Global.homeomorphMixedSpace K).symm.continuous
def archEquiv : AdelicGLn.InfiniteAdelicGL K n ≃ₜ* archGroup K n :=
  (unitsCongr (archMatrixEquiv K n).toMulEquiv (continuous_archMatrixEquiv K n)
    (continuous_archMatrixEquiv_symm K n)).trans
    { toMulEquiv := Subgroup.topEquiv.symm
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
def infEmb : archGroup K n →* AdelicGLn.AdelicGL K n :=
  (AdelicGLn.prodEquiv K n).symm.toMonoidHom.comp
    ((MonoidHom.inl _ _).comp (archEquiv K n).symm.toMonoidHom)
def finEmb : AdelicGLn.FiniteAdelicGL K n →* AdelicGLn.AdelicGL K n :=
  (AdelicGLn.prodEquiv K n).symm.toMonoidHom.comp (MonoidHom.inr _ _)
variable {K n}
variable (K n)
def archCompact : Subgroup (archGroup K n) := (Reduction.maxCompact (K := K) (n := n)).comap (infEmb K n)
end AutomorphicForm
end
end GroundTheory.Automorphic


