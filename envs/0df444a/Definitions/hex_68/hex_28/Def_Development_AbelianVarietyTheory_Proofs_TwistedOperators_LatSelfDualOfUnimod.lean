-- Prove2me | Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:38:27.040317+00:00
-- url     : https://prove2.me/theorems/68282fac-55a9-5d7f-9dd0-1ec6f50d4838
-- title:
--   Lat Self Dual Of Unimod
-- statement:
--   Definitions and structural lemmas for Lat Self Dual Of Unimod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatSelfDualOfUnimod.lean

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f0.hex_f3.Thm_GlobalTheory_AdeleBaseChange_exists_toAd
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
namespace GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Ring
open Formalism.UG
variable {A : Type} [CommRing A]
def Unimod (S : Subring A) {n : ℕ} (U : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ i j, U i j ∈ S) ∧ ∃ U' : Matrix (Fin n) (Fin n) A, (∀ i j, U' i j ∈ S) ∧ U' * U = 1
def mixGL {n : ℕ} {e : A} (he : e * e = e) (a b : GL (Fin n) A) : GL (Fin n) A where
  val := e • a.val + (1 - e) • b.val
  inv := e • (a⁻¹).val + (1 - e) • (b⁻¹).val
  val_inv := by rw [GlobalTheory.IdemSupport.mix_mul he, Units.mul_inv, Units.mul_inv, GlobalTheory.IdemSupport.mix_self]
  inv_val := by rw [GlobalTheory.IdemSupport.mix_mul he, Units.inv_mul, Units.inv_mul, GlobalTheory.IdemSupport.mix_self]
def idM (A : Type) [CommRing A] (m n : ℕ) : Matrix (Fin m) (Fin n) A :=
  Matrix.of fun a b => if (a : ℕ) = b then 1 else 0
end Ring
section Lattice
open Formalism.UG Formalism.UG.P GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
end Lattice
section Local
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta
variable {D : D7}
abbrev sg (D : D7) : Ef D →+* Ef D := Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)
abbrev OA (D : D7) : Subring (Ef D) := Formalism.L2.Herm.intAf D.host.F D.host.E
def toAd (D : D7) : Ef D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E :=
  (GlobalTheory.AdeleBaseChange.exists_toAd D.host.F D.host.E).choose
def cpt (Q : Pl D.host.E) : Ef D →+* Q.adicCompletion D.host.E :=
  (Formalism.UG.evalV D.host.E Q).toRingHom.comp (toAd D)
abbrev loc (Q : Pl D.host.E) {n : ℕ} : GL (Fin n) (Ef D) →* GL (Fin n) (Q.adicCompletion D.host.E) :=
  GeneralLinearGroup.map (cpt Q)
def LeAt (Q : Pl D.host.E) {n : ℕ} (b a : GL (Fin n) (Ef D)) : Prop :=
  ∀ i j, cpt Q ((a⁻¹ * b).val i j) ∈ Q.adicCompletionIntegers D.host.E
end Local
section Frames
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
abbrev gramOf (V : HSp D) (β : GL (Fin V.rank) (Ef D)) : Matrix (Fin V.rank) (Fin V.rank) (Ef D) :=
  Formalism.UG.cT (sg D) β.val * ratM V.gram * β.val
end Frames
end GlobalTheory.StdFrames


