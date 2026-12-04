-- Prove2me | Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:40:54.982231+00:00
-- url     : https://prove2.me/theorems/9649471f-3d82-51be-9e02-4262f80d0967
-- title:
--   Diamond Element Integral Support Last Row
-- statement:
--   Definitions and structural lemmas for Diamond Element Integral Support Last Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondElementIntegralSupportLastRow.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_a2.Thm_GlobalTheory_Mem_Col2_AdComp_prV_zero_int_iff
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Dil
section Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem exists_psi (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)) (hw : w.under (𝓞 F) = v) :
    ∃ ψ : E ⊗[F] v.adicCompletion F →+* w.adicCompletion E, ∀ z, ψ (prV (E := E) v z) = adAt F w z := by
  have hs : Function.Surjective (prV (E := E) v) := fun x => ⟨_, Formalism.UG.P.afsplit_prV_IE v x⟩
  have hk : RingHom.ker (prV (E := E) v) ≤ RingHom.ker (adAt F w) := fun z hz =>
    ((GlobalTheory.Mem.Col2.AdComp.prV_zero_int_iff F E v z).1.1 hz) w hw
  exact ⟨RingHom.liftOfSurjective (prV (E := E) v) hs ⟨adAt F w, hk⟩, fun z =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ z⟩
def psi (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)) (hw : w.under (𝓞 F) = v) :
    E ⊗[F] v.adicCompletion F →+* w.adicCompletion E := (exists_psi v w hw).choose
theorem incl_mem_intV (v : HeightOneSpectrum (𝓞 F)) (o : 𝓞 E) :
    Formalism.UG.inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E o) ∈ intV E v :=
  Subring.subset_closure (Or.inl ⟨⟨_, ⟨o, rfl⟩⟩, rfl⟩)
def kap (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) : 𝓞 E →+* intV E v :=
  ((Formalism.UG.inclE (F := F) (v.adicCompletion F)).comp (algebraMap (𝓞 E) E)).codRestrict (intV E v)
    fun o => incl_mem_intV v o
end Comp
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)
def IsBase (S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad) (π : 𝓞 E) : Prop :=
  ∀ x, x ∈ S.Lb ↔ ∀ j : Fin n, ∃ r : 𝓞 E, x j = (r : E) ∧ (j.1 + 1 = n → π ∣ r)
def ee (n : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (j : Fin n) : Fin n → E ⊗[F] v.adicCompletion F :=
  fun i => Formalism.UG.inclE (F := F) (v.adicCompletion F) ((Pi.single j 1 : Fin n → E) i)
end Loc
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)
end Main
end GlobalTheory.Mem.Dil


