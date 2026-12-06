-- Prove2me | Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:35.662576+00:00
-- url     : https://prove2.me/theorems/fd0720f9-7698-59f1-b192-fc53c9b58301
-- title:
--   Isotropic Plane Complement Ideal
-- statement:
--   Definitions and structural lemmas for Isotropic Plane Complement Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneComplementIdeal.lean

import Mathlib
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_f4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinates
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_93.hex_16.Thm_GlobalTheory_PlaneSkewSplit_form_add_left
import Theorems.hex_26.hex_34.Thm_GlobalTheory_PlaneSkewSplit_form_smul_left
import Theorems.hex_5b.hex_c4.Thm_GlobalTheory_PlaneSkew_form_smul_left
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_0b.hex_67.Thm_GlobalTheory_SplitUnitary_form_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
noncomputable section
namespace GlobalTheory.ThK.Relat
open GlobalTheory.PlaneSkew
section Geometry
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def formLin (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (b : Fin n → E) : (Fin n → E) →ₗ[E] E where
  toFun a := form σ J a b
  map_add' a a' := GlobalTheory.PlaneSkewSplit.form_add_left σ J a a' b
  map_smul' c a := form_smul_left J c a b
end Geometry
section Vacua
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Vacua
section Plane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Plane
end GlobalTheory.ThK.Relat
end


