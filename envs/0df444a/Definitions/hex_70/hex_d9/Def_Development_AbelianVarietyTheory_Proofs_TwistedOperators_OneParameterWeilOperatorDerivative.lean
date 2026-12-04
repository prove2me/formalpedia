-- Prove2me | Definitions.hex_70.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParameterWeilOperatorDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParameterWeilOperatorDerivative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:13:21.346456+00:00
-- url     : https://prove2.me/theorems/70d99f7c-4b5b-5a48-bcd6-8757ddf6365a
-- title:
--   One Parameter Weil Operator Derivative
-- statement:
--   Definitions and structural lemmas for One Parameter Weil Operator Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParameterWeilOperatorDerivative.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_Pj_evI_add
import Theorems.hex_f0.hex_7b.Thm_Formalism_L2_Pj_evI_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
namespace GlobalTheory.ArchLineAct
variable {F : Type} [Field F] [NumberField F]
def archLift {κ : Type} (x : κ → mixedEmbedding.mixedSpace F) : κ → AF F :=
  fun i => (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (x i), (0 : FiniteAdeleRing (𝓞 F) F)) : AF F)
def archPart {κ : Type} (z : κ → AF F) : κ → mixedEmbedding.mixedSpace F := fun i => evI F (z i)
def evIHom : AF F →+* mixedEmbedding.mixedSpace F :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
    (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
def finHom : AF F →+* FiniteAdeleRing (𝓞 F) F := RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
theorem evI_add (a b : AF F) : evI F (a + b) = evI F a + evI F b := map_add evIHom a b
theorem evI_mul (a b : AF F) : evI F (a * b) = evI F a * evI F b := map_mul evIHom a b
theorem archLift_add {κ : Type} (x y : κ → mixedEmbedding.mixedSpace F) :
    archLift (x + y) = archLift x + archLift y := by
  funext i
  refine Prod.ext ?_ ?_
  · exact map_add (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (x i) (y i)
  · exact (add_zero (0 : FiniteAdeleRing (𝓞 F) F)).symm
theorem evI_realAd (c : ℝ) : evI F (realAd F c) = algebraMap ℝ (mixedEmbedding.mixedSpace F) c :=
  RingEquiv.apply_symm_apply _ _
theorem archLift_smul {κ : Type} (c : ℝ) (x : κ → mixedEmbedding.mixedSpace F) :
    archLift (c • x) = realAd F c • archLift x := by
  funext i
  refine Prod.ext ?_ ?_
  · show (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (c • x i) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (algebraMap ℝ _ c) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (x i)
    rw [Algebra.smul_def, map_mul]
  · show (0 : FiniteAdeleRing (𝓞 F) F) = 0 * 0
    rw [mul_zero]
theorem archPart_add {κ : Type} (z z' : κ → AF F) : archPart (z + z') = archPart z + archPart z' :=
  funext fun i => evI_add (z i) (z' i)
theorem archPart_smul {κ : Type} (c : ℝ) (z : κ → AF F) : archPart (realAd F c • z) = c • archPart z := by
  funext i
  show evI F (realAd F c * z i) = c • evI F (z i)
  rw [evI_mul, evI_realAd, Algebra.smul_def]
end GlobalTheory.ArchLineAct
end
noncomputable section
namespace GlobalTheory.ArchLineAct
variable {F : Type} [Field F] [NumberField F]
section Coord
variable {κ : Type} [Fintype κ] {W : Type} [AddCommGroup W] [Module (AF F) W] {Bf : W → W → AF F}
def archMap (co : GlobalTheory.WeilM.Darboux Bf κ) (L : W →ₗ[AF F] W) :
    ((κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)) →ₗ[ℝ]
      ((κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)) where
  toFun w := (archPart (co.e (L (co.e.symm (archLift w.1, archLift w.2)))).1,
    archPart (co.e (L (co.e.symm (archLift w.1, archLift w.2)))).2)
  map_add' w w' := by
    have e : ((archLift (w + w').1, archLift (w + w').2) : (κ → AF F) × (κ → AF F)) =
        (archLift w.1, archLift w.2) + (archLift w'.1, archLift w'.2) := by
      rw [Prod.fst_add, Prod.snd_add, archLift_add, archLift_add]; rfl
    rw [e, map_add, map_add, map_add]
    exact Prod.ext (archPart_add _ _) (archPart_add _ _)
  map_smul' c w := by
    have e : ((archLift (c • w).1, archLift (c • w).2) : (κ → AF F) × (κ → AF F)) =
        realAd F c • (archLift w.1, archLift w.2) := by
      rw [Prod.smul_fst, Prod.smul_snd, archLift_smul, archLift_smul]; rfl
    rw [e, map_smul, map_smul, map_smul]
    exact Prod.ext (archPart_smul _ _) (archPart_smul _ _)
end Coord
end GlobalTheory.ArchLineAct
end
noncomputable section
namespace GlobalTheory.ArchLineAct
section Mat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def rmulT {m n : ℕ} (N : Matrix (Fin n) (Fin n) (AE F E)) :
    Matrix (Fin m) (Fin n) (AE F E) →ₗ[AF F] Matrix (Fin m) (Fin n) (AE F E) where
  toFun x := x * Nᵀ
  map_add' x y := Matrix.add_mul x y Nᵀ
  map_smul' c x := Matrix.smul_mul c x Nᵀ
def lmulL {m n k : ℕ} (u : Matrix (Fin m) (Fin n) (AE F E)) :
    Matrix (Fin n) (Fin k) (AE F E) →ₗ[AF F] Matrix (Fin m) (Fin k) (AE F E) where
  toFun N := u * N
  map_add' := Matrix.mul_add u
  map_smul' c N := Matrix.mul_smul u c N
end Mat
end GlobalTheory.ArchLineAct
end


